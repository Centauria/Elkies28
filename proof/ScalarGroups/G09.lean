import ScalarRows.H089
import ScalarRows.H090
import ScalarRows.H091
import ScalarRows.H092
import ScalarRows.H093
import ScalarRows.H094
import ScalarRows.H095
import ScalarRows.H096
import ScalarRows.H097
import ScalarRows.H098
import ScalarRows.H099

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [142640,142740). -/
theorem I090 (i : Fin 149155) (hlo : 142640 ≤ i.val) (hhi : i.val < 142740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 142690
  case pos =>
    by_cases h : i.val < 142665
    case pos =>
      by_cases h : i.val < 142652
      case pos =>
        by_cases h : i.val < 142646
        case pos =>
          by_cases h : i.val < 142643
          case pos =>
            by_cases h : i.val < 142641
            case pos =>
              have hir : i = (142640 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142640
            case neg =>
              by_cases h : i.val < 142642
              case pos =>
                have hir : i = (142641 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142641
              case neg =>
                have hir : i = (142642 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142642
          case neg =>
            by_cases h : i.val < 142644
            case pos =>
              have hir : i = (142643 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142643
            case neg =>
              by_cases h : i.val < 142645
              case pos =>
                have hir : i = (142644 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142644
              case neg =>
                have hir : i = (142645 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142645
        case neg =>
          by_cases h : i.val < 142649
          case pos =>
            by_cases h : i.val < 142647
            case pos =>
              have hir : i = (142646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142646
            case neg =>
              by_cases h : i.val < 142648
              case pos =>
                have hir : i = (142647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142647
              case neg =>
                have hir : i = (142648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142648
          case neg =>
            by_cases h : i.val < 142650
            case pos =>
              have hir : i = (142649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142649
            case neg =>
              by_cases h : i.val < 142651
              case pos =>
                have hir : i = (142650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142650
              case neg =>
                have hir : i = (142651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142651
      case neg =>
        by_cases h : i.val < 142658
        case pos =>
          by_cases h : i.val < 142655
          case pos =>
            by_cases h : i.val < 142653
            case pos =>
              have hir : i = (142652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142652
            case neg =>
              by_cases h : i.val < 142654
              case pos =>
                have hir : i = (142653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142653
              case neg =>
                have hir : i = (142654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142654
          case neg =>
            by_cases h : i.val < 142656
            case pos =>
              have hir : i = (142655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142655
            case neg =>
              by_cases h : i.val < 142657
              case pos =>
                have hir : i = (142656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142656
              case neg =>
                have hir : i = (142657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142657
        case neg =>
          by_cases h : i.val < 142661
          case pos =>
            by_cases h : i.val < 142659
            case pos =>
              have hir : i = (142658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142658
            case neg =>
              by_cases h : i.val < 142660
              case pos =>
                have hir : i = (142659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142659
              case neg =>
                have hir : i = (142660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142660
          case neg =>
            by_cases h : i.val < 142663
            case pos =>
              by_cases h : i.val < 142662
              case pos =>
                have hir : i = (142661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142661
              case neg =>
                have hir : i = (142662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142662
            case neg =>
              by_cases h : i.val < 142664
              case pos =>
                have hir : i = (142663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142663
              case neg =>
                have hir : i = (142664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142664
    case neg =>
      by_cases h : i.val < 142677
      case pos =>
        by_cases h : i.val < 142671
        case pos =>
          by_cases h : i.val < 142668
          case pos =>
            by_cases h : i.val < 142666
            case pos =>
              have hir : i = (142665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142665
            case neg =>
              by_cases h : i.val < 142667
              case pos =>
                have hir : i = (142666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142666
              case neg =>
                have hir : i = (142667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142667
          case neg =>
            by_cases h : i.val < 142669
            case pos =>
              have hir : i = (142668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142668
            case neg =>
              by_cases h : i.val < 142670
              case pos =>
                have hir : i = (142669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142669
              case neg =>
                have hir : i = (142670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142670
        case neg =>
          by_cases h : i.val < 142674
          case pos =>
            by_cases h : i.val < 142672
            case pos =>
              have hir : i = (142671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142671
            case neg =>
              by_cases h : i.val < 142673
              case pos =>
                have hir : i = (142672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142672
              case neg =>
                have hir : i = (142673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142673
          case neg =>
            by_cases h : i.val < 142675
            case pos =>
              have hir : i = (142674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142674
            case neg =>
              by_cases h : i.val < 142676
              case pos =>
                have hir : i = (142675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142675
              case neg =>
                have hir : i = (142676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142676
      case neg =>
        by_cases h : i.val < 142683
        case pos =>
          by_cases h : i.val < 142680
          case pos =>
            by_cases h : i.val < 142678
            case pos =>
              have hir : i = (142677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142677
            case neg =>
              by_cases h : i.val < 142679
              case pos =>
                have hir : i = (142678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142678
              case neg =>
                have hir : i = (142679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142679
          case neg =>
            by_cases h : i.val < 142681
            case pos =>
              have hir : i = (142680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142680
            case neg =>
              by_cases h : i.val < 142682
              case pos =>
                have hir : i = (142681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142681
              case neg =>
                have hir : i = (142682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142682
        case neg =>
          by_cases h : i.val < 142686
          case pos =>
            by_cases h : i.val < 142684
            case pos =>
              have hir : i = (142683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142683
            case neg =>
              by_cases h : i.val < 142685
              case pos =>
                have hir : i = (142684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142684
              case neg =>
                have hir : i = (142685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142685
          case neg =>
            by_cases h : i.val < 142688
            case pos =>
              by_cases h : i.val < 142687
              case pos =>
                have hir : i = (142686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142686
              case neg =>
                have hir : i = (142687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142687
            case neg =>
              by_cases h : i.val < 142689
              case pos =>
                have hir : i = (142688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142688
              case neg =>
                have hir : i = (142689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142689
  case neg =>
    by_cases h : i.val < 142715
    case pos =>
      by_cases h : i.val < 142702
      case pos =>
        by_cases h : i.val < 142696
        case pos =>
          by_cases h : i.val < 142693
          case pos =>
            by_cases h : i.val < 142691
            case pos =>
              have hir : i = (142690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142690
            case neg =>
              by_cases h : i.val < 142692
              case pos =>
                have hir : i = (142691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142691
              case neg =>
                have hir : i = (142692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142692
          case neg =>
            by_cases h : i.val < 142694
            case pos =>
              have hir : i = (142693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142693
            case neg =>
              by_cases h : i.val < 142695
              case pos =>
                have hir : i = (142694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142694
              case neg =>
                have hir : i = (142695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142695
        case neg =>
          by_cases h : i.val < 142699
          case pos =>
            by_cases h : i.val < 142697
            case pos =>
              have hir : i = (142696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142696
            case neg =>
              by_cases h : i.val < 142698
              case pos =>
                have hir : i = (142697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142697
              case neg =>
                have hir : i = (142698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142698
          case neg =>
            by_cases h : i.val < 142700
            case pos =>
              have hir : i = (142699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142699
            case neg =>
              by_cases h : i.val < 142701
              case pos =>
                have hir : i = (142700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142700
              case neg =>
                have hir : i = (142701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142701
      case neg =>
        by_cases h : i.val < 142708
        case pos =>
          by_cases h : i.val < 142705
          case pos =>
            by_cases h : i.val < 142703
            case pos =>
              have hir : i = (142702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142702
            case neg =>
              by_cases h : i.val < 142704
              case pos =>
                have hir : i = (142703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142703
              case neg =>
                have hir : i = (142704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142704
          case neg =>
            by_cases h : i.val < 142706
            case pos =>
              have hir : i = (142705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142705
            case neg =>
              by_cases h : i.val < 142707
              case pos =>
                have hir : i = (142706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142706
              case neg =>
                have hir : i = (142707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142707
        case neg =>
          by_cases h : i.val < 142711
          case pos =>
            by_cases h : i.val < 142709
            case pos =>
              have hir : i = (142708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142708
            case neg =>
              by_cases h : i.val < 142710
              case pos =>
                have hir : i = (142709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142709
              case neg =>
                have hir : i = (142710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142710
          case neg =>
            by_cases h : i.val < 142713
            case pos =>
              by_cases h : i.val < 142712
              case pos =>
                have hir : i = (142711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142711
              case neg =>
                have hir : i = (142712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142712
            case neg =>
              by_cases h : i.val < 142714
              case pos =>
                have hir : i = (142713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142713
              case neg =>
                have hir : i = (142714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142714
    case neg =>
      by_cases h : i.val < 142727
      case pos =>
        by_cases h : i.val < 142721
        case pos =>
          by_cases h : i.val < 142718
          case pos =>
            by_cases h : i.val < 142716
            case pos =>
              have hir : i = (142715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142715
            case neg =>
              by_cases h : i.val < 142717
              case pos =>
                have hir : i = (142716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142716
              case neg =>
                have hir : i = (142717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142717
          case neg =>
            by_cases h : i.val < 142719
            case pos =>
              have hir : i = (142718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142718
            case neg =>
              by_cases h : i.val < 142720
              case pos =>
                have hir : i = (142719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142719
              case neg =>
                have hir : i = (142720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142720
        case neg =>
          by_cases h : i.val < 142724
          case pos =>
            by_cases h : i.val < 142722
            case pos =>
              have hir : i = (142721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142721
            case neg =>
              by_cases h : i.val < 142723
              case pos =>
                have hir : i = (142722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142722
              case neg =>
                have hir : i = (142723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142723
          case neg =>
            by_cases h : i.val < 142725
            case pos =>
              have hir : i = (142724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142724
            case neg =>
              by_cases h : i.val < 142726
              case pos =>
                have hir : i = (142725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142725
              case neg =>
                have hir : i = (142726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142726
      case neg =>
        by_cases h : i.val < 142733
        case pos =>
          by_cases h : i.val < 142730
          case pos =>
            by_cases h : i.val < 142728
            case pos =>
              have hir : i = (142727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142727
            case neg =>
              by_cases h : i.val < 142729
              case pos =>
                have hir : i = (142728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142728
              case neg =>
                have hir : i = (142729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142729
          case neg =>
            by_cases h : i.val < 142731
            case pos =>
              have hir : i = (142730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142730
            case neg =>
              by_cases h : i.val < 142732
              case pos =>
                have hir : i = (142731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142731
              case neg =>
                have hir : i = (142732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142732
        case neg =>
          by_cases h : i.val < 142736
          case pos =>
            by_cases h : i.val < 142734
            case pos =>
              have hir : i = (142733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142733
            case neg =>
              by_cases h : i.val < 142735
              case pos =>
                have hir : i = (142734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142734
              case neg =>
                have hir : i = (142735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142735
          case neg =>
            by_cases h : i.val < 142738
            case pos =>
              by_cases h : i.val < 142737
              case pos =>
                have hir : i = (142736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142736
              case neg =>
                have hir : i = (142737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142737
            case neg =>
              by_cases h : i.val < 142739
              case pos =>
                have hir : i = (142738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142738
              case neg =>
                have hir : i = (142739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I090

/-- The complete scalar relation interval [142740,142840). -/
theorem I091 (i : Fin 149155) (hlo : 142740 ≤ i.val) (hhi : i.val < 142840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 142790
  case pos =>
    by_cases h : i.val < 142765
    case pos =>
      by_cases h : i.val < 142752
      case pos =>
        by_cases h : i.val < 142746
        case pos =>
          by_cases h : i.val < 142743
          case pos =>
            by_cases h : i.val < 142741
            case pos =>
              have hir : i = (142740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142740
            case neg =>
              by_cases h : i.val < 142742
              case pos =>
                have hir : i = (142741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142741
              case neg =>
                have hir : i = (142742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142742
          case neg =>
            by_cases h : i.val < 142744
            case pos =>
              have hir : i = (142743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142743
            case neg =>
              by_cases h : i.val < 142745
              case pos =>
                have hir : i = (142744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142744
              case neg =>
                have hir : i = (142745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142745
        case neg =>
          by_cases h : i.val < 142749
          case pos =>
            by_cases h : i.val < 142747
            case pos =>
              have hir : i = (142746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142746
            case neg =>
              by_cases h : i.val < 142748
              case pos =>
                have hir : i = (142747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142747
              case neg =>
                have hir : i = (142748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142748
          case neg =>
            by_cases h : i.val < 142750
            case pos =>
              have hir : i = (142749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142749
            case neg =>
              by_cases h : i.val < 142751
              case pos =>
                have hir : i = (142750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142750
              case neg =>
                have hir : i = (142751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142751
      case neg =>
        by_cases h : i.val < 142758
        case pos =>
          by_cases h : i.val < 142755
          case pos =>
            by_cases h : i.val < 142753
            case pos =>
              have hir : i = (142752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142752
            case neg =>
              by_cases h : i.val < 142754
              case pos =>
                have hir : i = (142753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142753
              case neg =>
                have hir : i = (142754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142754
          case neg =>
            by_cases h : i.val < 142756
            case pos =>
              have hir : i = (142755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142755
            case neg =>
              by_cases h : i.val < 142757
              case pos =>
                have hir : i = (142756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142756
              case neg =>
                have hir : i = (142757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142757
        case neg =>
          by_cases h : i.val < 142761
          case pos =>
            by_cases h : i.val < 142759
            case pos =>
              have hir : i = (142758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142758
            case neg =>
              by_cases h : i.val < 142760
              case pos =>
                have hir : i = (142759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142759
              case neg =>
                have hir : i = (142760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142760
          case neg =>
            by_cases h : i.val < 142763
            case pos =>
              by_cases h : i.val < 142762
              case pos =>
                have hir : i = (142761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142761
              case neg =>
                have hir : i = (142762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142762
            case neg =>
              by_cases h : i.val < 142764
              case pos =>
                have hir : i = (142763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142763
              case neg =>
                have hir : i = (142764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142764
    case neg =>
      by_cases h : i.val < 142777
      case pos =>
        by_cases h : i.val < 142771
        case pos =>
          by_cases h : i.val < 142768
          case pos =>
            by_cases h : i.val < 142766
            case pos =>
              have hir : i = (142765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142765
            case neg =>
              by_cases h : i.val < 142767
              case pos =>
                have hir : i = (142766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142766
              case neg =>
                have hir : i = (142767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142767
          case neg =>
            by_cases h : i.val < 142769
            case pos =>
              have hir : i = (142768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142768
            case neg =>
              by_cases h : i.val < 142770
              case pos =>
                have hir : i = (142769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142769
              case neg =>
                have hir : i = (142770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142770
        case neg =>
          by_cases h : i.val < 142774
          case pos =>
            by_cases h : i.val < 142772
            case pos =>
              have hir : i = (142771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142771
            case neg =>
              by_cases h : i.val < 142773
              case pos =>
                have hir : i = (142772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142772
              case neg =>
                have hir : i = (142773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142773
          case neg =>
            by_cases h : i.val < 142775
            case pos =>
              have hir : i = (142774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142774
            case neg =>
              by_cases h : i.val < 142776
              case pos =>
                have hir : i = (142775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142775
              case neg =>
                have hir : i = (142776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142776
      case neg =>
        by_cases h : i.val < 142783
        case pos =>
          by_cases h : i.val < 142780
          case pos =>
            by_cases h : i.val < 142778
            case pos =>
              have hir : i = (142777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142777
            case neg =>
              by_cases h : i.val < 142779
              case pos =>
                have hir : i = (142778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142778
              case neg =>
                have hir : i = (142779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142779
          case neg =>
            by_cases h : i.val < 142781
            case pos =>
              have hir : i = (142780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142780
            case neg =>
              by_cases h : i.val < 142782
              case pos =>
                have hir : i = (142781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142781
              case neg =>
                have hir : i = (142782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142782
        case neg =>
          by_cases h : i.val < 142786
          case pos =>
            by_cases h : i.val < 142784
            case pos =>
              have hir : i = (142783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142783
            case neg =>
              by_cases h : i.val < 142785
              case pos =>
                have hir : i = (142784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142784
              case neg =>
                have hir : i = (142785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142785
          case neg =>
            by_cases h : i.val < 142788
            case pos =>
              by_cases h : i.val < 142787
              case pos =>
                have hir : i = (142786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142786
              case neg =>
                have hir : i = (142787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142787
            case neg =>
              by_cases h : i.val < 142789
              case pos =>
                have hir : i = (142788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142788
              case neg =>
                have hir : i = (142789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142789
  case neg =>
    by_cases h : i.val < 142815
    case pos =>
      by_cases h : i.val < 142802
      case pos =>
        by_cases h : i.val < 142796
        case pos =>
          by_cases h : i.val < 142793
          case pos =>
            by_cases h : i.val < 142791
            case pos =>
              have hir : i = (142790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142790
            case neg =>
              by_cases h : i.val < 142792
              case pos =>
                have hir : i = (142791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142791
              case neg =>
                have hir : i = (142792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142792
          case neg =>
            by_cases h : i.val < 142794
            case pos =>
              have hir : i = (142793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142793
            case neg =>
              by_cases h : i.val < 142795
              case pos =>
                have hir : i = (142794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142794
              case neg =>
                have hir : i = (142795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142795
        case neg =>
          by_cases h : i.val < 142799
          case pos =>
            by_cases h : i.val < 142797
            case pos =>
              have hir : i = (142796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142796
            case neg =>
              by_cases h : i.val < 142798
              case pos =>
                have hir : i = (142797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142797
              case neg =>
                have hir : i = (142798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142798
          case neg =>
            by_cases h : i.val < 142800
            case pos =>
              have hir : i = (142799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142799
            case neg =>
              by_cases h : i.val < 142801
              case pos =>
                have hir : i = (142800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142800
              case neg =>
                have hir : i = (142801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142801
      case neg =>
        by_cases h : i.val < 142808
        case pos =>
          by_cases h : i.val < 142805
          case pos =>
            by_cases h : i.val < 142803
            case pos =>
              have hir : i = (142802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142802
            case neg =>
              by_cases h : i.val < 142804
              case pos =>
                have hir : i = (142803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142803
              case neg =>
                have hir : i = (142804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142804
          case neg =>
            by_cases h : i.val < 142806
            case pos =>
              have hir : i = (142805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142805
            case neg =>
              by_cases h : i.val < 142807
              case pos =>
                have hir : i = (142806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142806
              case neg =>
                have hir : i = (142807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142807
        case neg =>
          by_cases h : i.val < 142811
          case pos =>
            by_cases h : i.val < 142809
            case pos =>
              have hir : i = (142808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142808
            case neg =>
              by_cases h : i.val < 142810
              case pos =>
                have hir : i = (142809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142809
              case neg =>
                have hir : i = (142810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142810
          case neg =>
            by_cases h : i.val < 142813
            case pos =>
              by_cases h : i.val < 142812
              case pos =>
                have hir : i = (142811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142811
              case neg =>
                have hir : i = (142812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142812
            case neg =>
              by_cases h : i.val < 142814
              case pos =>
                have hir : i = (142813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142813
              case neg =>
                have hir : i = (142814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142814
    case neg =>
      by_cases h : i.val < 142827
      case pos =>
        by_cases h : i.val < 142821
        case pos =>
          by_cases h : i.val < 142818
          case pos =>
            by_cases h : i.val < 142816
            case pos =>
              have hir : i = (142815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142815
            case neg =>
              by_cases h : i.val < 142817
              case pos =>
                have hir : i = (142816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142816
              case neg =>
                have hir : i = (142817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142817
          case neg =>
            by_cases h : i.val < 142819
            case pos =>
              have hir : i = (142818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142818
            case neg =>
              by_cases h : i.val < 142820
              case pos =>
                have hir : i = (142819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142819
              case neg =>
                have hir : i = (142820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142820
        case neg =>
          by_cases h : i.val < 142824
          case pos =>
            by_cases h : i.val < 142822
            case pos =>
              have hir : i = (142821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142821
            case neg =>
              by_cases h : i.val < 142823
              case pos =>
                have hir : i = (142822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142822
              case neg =>
                have hir : i = (142823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142823
          case neg =>
            by_cases h : i.val < 142825
            case pos =>
              have hir : i = (142824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142824
            case neg =>
              by_cases h : i.val < 142826
              case pos =>
                have hir : i = (142825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142825
              case neg =>
                have hir : i = (142826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142826
      case neg =>
        by_cases h : i.val < 142833
        case pos =>
          by_cases h : i.val < 142830
          case pos =>
            by_cases h : i.val < 142828
            case pos =>
              have hir : i = (142827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142827
            case neg =>
              by_cases h : i.val < 142829
              case pos =>
                have hir : i = (142828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142828
              case neg =>
                have hir : i = (142829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142829
          case neg =>
            by_cases h : i.val < 142831
            case pos =>
              have hir : i = (142830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142830
            case neg =>
              by_cases h : i.val < 142832
              case pos =>
                have hir : i = (142831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142831
              case neg =>
                have hir : i = (142832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142832
        case neg =>
          by_cases h : i.val < 142836
          case pos =>
            by_cases h : i.val < 142834
            case pos =>
              have hir : i = (142833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142833
            case neg =>
              by_cases h : i.val < 142835
              case pos =>
                have hir : i = (142834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142834
              case neg =>
                have hir : i = (142835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142835
          case neg =>
            by_cases h : i.val < 142838
            case pos =>
              by_cases h : i.val < 142837
              case pos =>
                have hir : i = (142836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142836
              case neg =>
                have hir : i = (142837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142837
            case neg =>
              by_cases h : i.val < 142839
              case pos =>
                have hir : i = (142838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142838
              case neg =>
                have hir : i = (142839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I091

/-- The complete scalar relation interval [142840,142940). -/
theorem I092 (i : Fin 149155) (hlo : 142840 ≤ i.val) (hhi : i.val < 142940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 142890
  case pos =>
    by_cases h : i.val < 142865
    case pos =>
      by_cases h : i.val < 142852
      case pos =>
        by_cases h : i.val < 142846
        case pos =>
          by_cases h : i.val < 142843
          case pos =>
            by_cases h : i.val < 142841
            case pos =>
              have hir : i = (142840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142840
            case neg =>
              by_cases h : i.val < 142842
              case pos =>
                have hir : i = (142841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142841
              case neg =>
                have hir : i = (142842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142842
          case neg =>
            by_cases h : i.val < 142844
            case pos =>
              have hir : i = (142843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142843
            case neg =>
              by_cases h : i.val < 142845
              case pos =>
                have hir : i = (142844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142844
              case neg =>
                have hir : i = (142845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142845
        case neg =>
          by_cases h : i.val < 142849
          case pos =>
            by_cases h : i.val < 142847
            case pos =>
              have hir : i = (142846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142846
            case neg =>
              by_cases h : i.val < 142848
              case pos =>
                have hir : i = (142847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142847
              case neg =>
                have hir : i = (142848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142848
          case neg =>
            by_cases h : i.val < 142850
            case pos =>
              have hir : i = (142849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142849
            case neg =>
              by_cases h : i.val < 142851
              case pos =>
                have hir : i = (142850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142850
              case neg =>
                have hir : i = (142851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142851
      case neg =>
        by_cases h : i.val < 142858
        case pos =>
          by_cases h : i.val < 142855
          case pos =>
            by_cases h : i.val < 142853
            case pos =>
              have hir : i = (142852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142852
            case neg =>
              by_cases h : i.val < 142854
              case pos =>
                have hir : i = (142853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142853
              case neg =>
                have hir : i = (142854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142854
          case neg =>
            by_cases h : i.val < 142856
            case pos =>
              have hir : i = (142855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142855
            case neg =>
              by_cases h : i.val < 142857
              case pos =>
                have hir : i = (142856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142856
              case neg =>
                have hir : i = (142857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142857
        case neg =>
          by_cases h : i.val < 142861
          case pos =>
            by_cases h : i.val < 142859
            case pos =>
              have hir : i = (142858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142858
            case neg =>
              by_cases h : i.val < 142860
              case pos =>
                have hir : i = (142859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142859
              case neg =>
                have hir : i = (142860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142860
          case neg =>
            by_cases h : i.val < 142863
            case pos =>
              by_cases h : i.val < 142862
              case pos =>
                have hir : i = (142861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142861
              case neg =>
                have hir : i = (142862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142862
            case neg =>
              by_cases h : i.val < 142864
              case pos =>
                have hir : i = (142863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142863
              case neg =>
                have hir : i = (142864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142864
    case neg =>
      by_cases h : i.val < 142877
      case pos =>
        by_cases h : i.val < 142871
        case pos =>
          by_cases h : i.val < 142868
          case pos =>
            by_cases h : i.val < 142866
            case pos =>
              have hir : i = (142865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142865
            case neg =>
              by_cases h : i.val < 142867
              case pos =>
                have hir : i = (142866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142866
              case neg =>
                have hir : i = (142867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142867
          case neg =>
            by_cases h : i.val < 142869
            case pos =>
              have hir : i = (142868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142868
            case neg =>
              by_cases h : i.val < 142870
              case pos =>
                have hir : i = (142869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142869
              case neg =>
                have hir : i = (142870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142870
        case neg =>
          by_cases h : i.val < 142874
          case pos =>
            by_cases h : i.val < 142872
            case pos =>
              have hir : i = (142871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142871
            case neg =>
              by_cases h : i.val < 142873
              case pos =>
                have hir : i = (142872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142872
              case neg =>
                have hir : i = (142873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142873
          case neg =>
            by_cases h : i.val < 142875
            case pos =>
              have hir : i = (142874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142874
            case neg =>
              by_cases h : i.val < 142876
              case pos =>
                have hir : i = (142875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142875
              case neg =>
                have hir : i = (142876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142876
      case neg =>
        by_cases h : i.val < 142883
        case pos =>
          by_cases h : i.val < 142880
          case pos =>
            by_cases h : i.val < 142878
            case pos =>
              have hir : i = (142877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142877
            case neg =>
              by_cases h : i.val < 142879
              case pos =>
                have hir : i = (142878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142878
              case neg =>
                have hir : i = (142879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142879
          case neg =>
            by_cases h : i.val < 142881
            case pos =>
              have hir : i = (142880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142880
            case neg =>
              by_cases h : i.val < 142882
              case pos =>
                have hir : i = (142881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142881
              case neg =>
                have hir : i = (142882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142882
        case neg =>
          by_cases h : i.val < 142886
          case pos =>
            by_cases h : i.val < 142884
            case pos =>
              have hir : i = (142883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142883
            case neg =>
              by_cases h : i.val < 142885
              case pos =>
                have hir : i = (142884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142884
              case neg =>
                have hir : i = (142885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142885
          case neg =>
            by_cases h : i.val < 142888
            case pos =>
              by_cases h : i.val < 142887
              case pos =>
                have hir : i = (142886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142886
              case neg =>
                have hir : i = (142887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142887
            case neg =>
              by_cases h : i.val < 142889
              case pos =>
                have hir : i = (142888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142888
              case neg =>
                have hir : i = (142889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142889
  case neg =>
    by_cases h : i.val < 142915
    case pos =>
      by_cases h : i.val < 142902
      case pos =>
        by_cases h : i.val < 142896
        case pos =>
          by_cases h : i.val < 142893
          case pos =>
            by_cases h : i.val < 142891
            case pos =>
              have hir : i = (142890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142890
            case neg =>
              by_cases h : i.val < 142892
              case pos =>
                have hir : i = (142891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142891
              case neg =>
                have hir : i = (142892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142892
          case neg =>
            by_cases h : i.val < 142894
            case pos =>
              have hir : i = (142893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142893
            case neg =>
              by_cases h : i.val < 142895
              case pos =>
                have hir : i = (142894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142894
              case neg =>
                have hir : i = (142895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142895
        case neg =>
          by_cases h : i.val < 142899
          case pos =>
            by_cases h : i.val < 142897
            case pos =>
              have hir : i = (142896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142896
            case neg =>
              by_cases h : i.val < 142898
              case pos =>
                have hir : i = (142897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142897
              case neg =>
                have hir : i = (142898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142898
          case neg =>
            by_cases h : i.val < 142900
            case pos =>
              have hir : i = (142899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142899
            case neg =>
              by_cases h : i.val < 142901
              case pos =>
                have hir : i = (142900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142900
              case neg =>
                have hir : i = (142901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142901
      case neg =>
        by_cases h : i.val < 142908
        case pos =>
          by_cases h : i.val < 142905
          case pos =>
            by_cases h : i.val < 142903
            case pos =>
              have hir : i = (142902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142902
            case neg =>
              by_cases h : i.val < 142904
              case pos =>
                have hir : i = (142903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142903
              case neg =>
                have hir : i = (142904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142904
          case neg =>
            by_cases h : i.val < 142906
            case pos =>
              have hir : i = (142905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142905
            case neg =>
              by_cases h : i.val < 142907
              case pos =>
                have hir : i = (142906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142906
              case neg =>
                have hir : i = (142907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142907
        case neg =>
          by_cases h : i.val < 142911
          case pos =>
            by_cases h : i.val < 142909
            case pos =>
              have hir : i = (142908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142908
            case neg =>
              by_cases h : i.val < 142910
              case pos =>
                have hir : i = (142909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142909
              case neg =>
                have hir : i = (142910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142910
          case neg =>
            by_cases h : i.val < 142913
            case pos =>
              by_cases h : i.val < 142912
              case pos =>
                have hir : i = (142911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142911
              case neg =>
                have hir : i = (142912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142912
            case neg =>
              by_cases h : i.val < 142914
              case pos =>
                have hir : i = (142913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142913
              case neg =>
                have hir : i = (142914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142914
    case neg =>
      by_cases h : i.val < 142927
      case pos =>
        by_cases h : i.val < 142921
        case pos =>
          by_cases h : i.val < 142918
          case pos =>
            by_cases h : i.val < 142916
            case pos =>
              have hir : i = (142915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142915
            case neg =>
              by_cases h : i.val < 142917
              case pos =>
                have hir : i = (142916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142916
              case neg =>
                have hir : i = (142917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142917
          case neg =>
            by_cases h : i.val < 142919
            case pos =>
              have hir : i = (142918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142918
            case neg =>
              by_cases h : i.val < 142920
              case pos =>
                have hir : i = (142919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142919
              case neg =>
                have hir : i = (142920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142920
        case neg =>
          by_cases h : i.val < 142924
          case pos =>
            by_cases h : i.val < 142922
            case pos =>
              have hir : i = (142921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142921
            case neg =>
              by_cases h : i.val < 142923
              case pos =>
                have hir : i = (142922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142922
              case neg =>
                have hir : i = (142923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142923
          case neg =>
            by_cases h : i.val < 142925
            case pos =>
              have hir : i = (142924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142924
            case neg =>
              by_cases h : i.val < 142926
              case pos =>
                have hir : i = (142925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142925
              case neg =>
                have hir : i = (142926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142926
      case neg =>
        by_cases h : i.val < 142933
        case pos =>
          by_cases h : i.val < 142930
          case pos =>
            by_cases h : i.val < 142928
            case pos =>
              have hir : i = (142927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142927
            case neg =>
              by_cases h : i.val < 142929
              case pos =>
                have hir : i = (142928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142928
              case neg =>
                have hir : i = (142929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142929
          case neg =>
            by_cases h : i.val < 142931
            case pos =>
              have hir : i = (142930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142930
            case neg =>
              by_cases h : i.val < 142932
              case pos =>
                have hir : i = (142931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142931
              case neg =>
                have hir : i = (142932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142932
        case neg =>
          by_cases h : i.val < 142936
          case pos =>
            by_cases h : i.val < 142934
            case pos =>
              have hir : i = (142933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142933
            case neg =>
              by_cases h : i.val < 142935
              case pos =>
                have hir : i = (142934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142934
              case neg =>
                have hir : i = (142935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142935
          case neg =>
            by_cases h : i.val < 142938
            case pos =>
              by_cases h : i.val < 142937
              case pos =>
                have hir : i = (142936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142936
              case neg =>
                have hir : i = (142937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142937
            case neg =>
              by_cases h : i.val < 142939
              case pos =>
                have hir : i = (142938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142938
              case neg =>
                have hir : i = (142939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I092

/-- The complete scalar relation interval [142940,143040). -/
theorem I093 (i : Fin 149155) (hlo : 142940 ≤ i.val) (hhi : i.val < 143040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 142990
  case pos =>
    by_cases h : i.val < 142965
    case pos =>
      by_cases h : i.val < 142952
      case pos =>
        by_cases h : i.val < 142946
        case pos =>
          by_cases h : i.val < 142943
          case pos =>
            by_cases h : i.val < 142941
            case pos =>
              have hir : i = (142940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142940
            case neg =>
              by_cases h : i.val < 142942
              case pos =>
                have hir : i = (142941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142941
              case neg =>
                have hir : i = (142942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142942
          case neg =>
            by_cases h : i.val < 142944
            case pos =>
              have hir : i = (142943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142943
            case neg =>
              by_cases h : i.val < 142945
              case pos =>
                have hir : i = (142944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142944
              case neg =>
                have hir : i = (142945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142945
        case neg =>
          by_cases h : i.val < 142949
          case pos =>
            by_cases h : i.val < 142947
            case pos =>
              have hir : i = (142946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142946
            case neg =>
              by_cases h : i.val < 142948
              case pos =>
                have hir : i = (142947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142947
              case neg =>
                have hir : i = (142948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142948
          case neg =>
            by_cases h : i.val < 142950
            case pos =>
              have hir : i = (142949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142949
            case neg =>
              by_cases h : i.val < 142951
              case pos =>
                have hir : i = (142950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142950
              case neg =>
                have hir : i = (142951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142951
      case neg =>
        by_cases h : i.val < 142958
        case pos =>
          by_cases h : i.val < 142955
          case pos =>
            by_cases h : i.val < 142953
            case pos =>
              have hir : i = (142952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142952
            case neg =>
              by_cases h : i.val < 142954
              case pos =>
                have hir : i = (142953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142953
              case neg =>
                have hir : i = (142954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142954
          case neg =>
            by_cases h : i.val < 142956
            case pos =>
              have hir : i = (142955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142955
            case neg =>
              by_cases h : i.val < 142957
              case pos =>
                have hir : i = (142956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142956
              case neg =>
                have hir : i = (142957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142957
        case neg =>
          by_cases h : i.val < 142961
          case pos =>
            by_cases h : i.val < 142959
            case pos =>
              have hir : i = (142958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142958
            case neg =>
              by_cases h : i.val < 142960
              case pos =>
                have hir : i = (142959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142959
              case neg =>
                have hir : i = (142960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142960
          case neg =>
            by_cases h : i.val < 142963
            case pos =>
              by_cases h : i.val < 142962
              case pos =>
                have hir : i = (142961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142961
              case neg =>
                have hir : i = (142962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142962
            case neg =>
              by_cases h : i.val < 142964
              case pos =>
                have hir : i = (142963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142963
              case neg =>
                have hir : i = (142964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142964
    case neg =>
      by_cases h : i.val < 142977
      case pos =>
        by_cases h : i.val < 142971
        case pos =>
          by_cases h : i.val < 142968
          case pos =>
            by_cases h : i.val < 142966
            case pos =>
              have hir : i = (142965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142965
            case neg =>
              by_cases h : i.val < 142967
              case pos =>
                have hir : i = (142966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142966
              case neg =>
                have hir : i = (142967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142967
          case neg =>
            by_cases h : i.val < 142969
            case pos =>
              have hir : i = (142968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142968
            case neg =>
              by_cases h : i.val < 142970
              case pos =>
                have hir : i = (142969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142969
              case neg =>
                have hir : i = (142970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142970
        case neg =>
          by_cases h : i.val < 142974
          case pos =>
            by_cases h : i.val < 142972
            case pos =>
              have hir : i = (142971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142971
            case neg =>
              by_cases h : i.val < 142973
              case pos =>
                have hir : i = (142972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142972
              case neg =>
                have hir : i = (142973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142973
          case neg =>
            by_cases h : i.val < 142975
            case pos =>
              have hir : i = (142974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142974
            case neg =>
              by_cases h : i.val < 142976
              case pos =>
                have hir : i = (142975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142975
              case neg =>
                have hir : i = (142976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142976
      case neg =>
        by_cases h : i.val < 142983
        case pos =>
          by_cases h : i.val < 142980
          case pos =>
            by_cases h : i.val < 142978
            case pos =>
              have hir : i = (142977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142977
            case neg =>
              by_cases h : i.val < 142979
              case pos =>
                have hir : i = (142978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142978
              case neg =>
                have hir : i = (142979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142979
          case neg =>
            by_cases h : i.val < 142981
            case pos =>
              have hir : i = (142980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142980
            case neg =>
              by_cases h : i.val < 142982
              case pos =>
                have hir : i = (142981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142981
              case neg =>
                have hir : i = (142982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142982
        case neg =>
          by_cases h : i.val < 142986
          case pos =>
            by_cases h : i.val < 142984
            case pos =>
              have hir : i = (142983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142983
            case neg =>
              by_cases h : i.val < 142985
              case pos =>
                have hir : i = (142984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142984
              case neg =>
                have hir : i = (142985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142985
          case neg =>
            by_cases h : i.val < 142988
            case pos =>
              by_cases h : i.val < 142987
              case pos =>
                have hir : i = (142986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142986
              case neg =>
                have hir : i = (142987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142987
            case neg =>
              by_cases h : i.val < 142989
              case pos =>
                have hir : i = (142988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142988
              case neg =>
                have hir : i = (142989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142989
  case neg =>
    by_cases h : i.val < 143015
    case pos =>
      by_cases h : i.val < 143002
      case pos =>
        by_cases h : i.val < 142996
        case pos =>
          by_cases h : i.val < 142993
          case pos =>
            by_cases h : i.val < 142991
            case pos =>
              have hir : i = (142990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142990
            case neg =>
              by_cases h : i.val < 142992
              case pos =>
                have hir : i = (142991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142991
              case neg =>
                have hir : i = (142992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142992
          case neg =>
            by_cases h : i.val < 142994
            case pos =>
              have hir : i = (142993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142993
            case neg =>
              by_cases h : i.val < 142995
              case pos =>
                have hir : i = (142994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142994
              case neg =>
                have hir : i = (142995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142995
        case neg =>
          by_cases h : i.val < 142999
          case pos =>
            by_cases h : i.val < 142997
            case pos =>
              have hir : i = (142996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142996
            case neg =>
              by_cases h : i.val < 142998
              case pos =>
                have hir : i = (142997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142997
              case neg =>
                have hir : i = (142998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_142998
          case neg =>
            by_cases h : i.val < 143000
            case pos =>
              have hir : i = (142999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_142999
            case neg =>
              by_cases h : i.val < 143001
              case pos =>
                have hir : i = (143000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143000
              case neg =>
                have hir : i = (143001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143001
      case neg =>
        by_cases h : i.val < 143008
        case pos =>
          by_cases h : i.val < 143005
          case pos =>
            by_cases h : i.val < 143003
            case pos =>
              have hir : i = (143002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143002
            case neg =>
              by_cases h : i.val < 143004
              case pos =>
                have hir : i = (143003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143003
              case neg =>
                have hir : i = (143004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143004
          case neg =>
            by_cases h : i.val < 143006
            case pos =>
              have hir : i = (143005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143005
            case neg =>
              by_cases h : i.val < 143007
              case pos =>
                have hir : i = (143006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143006
              case neg =>
                have hir : i = (143007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143007
        case neg =>
          by_cases h : i.val < 143011
          case pos =>
            by_cases h : i.val < 143009
            case pos =>
              have hir : i = (143008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143008
            case neg =>
              by_cases h : i.val < 143010
              case pos =>
                have hir : i = (143009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143009
              case neg =>
                have hir : i = (143010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143010
          case neg =>
            by_cases h : i.val < 143013
            case pos =>
              by_cases h : i.val < 143012
              case pos =>
                have hir : i = (143011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143011
              case neg =>
                have hir : i = (143012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143012
            case neg =>
              by_cases h : i.val < 143014
              case pos =>
                have hir : i = (143013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143013
              case neg =>
                have hir : i = (143014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143014
    case neg =>
      by_cases h : i.val < 143027
      case pos =>
        by_cases h : i.val < 143021
        case pos =>
          by_cases h : i.val < 143018
          case pos =>
            by_cases h : i.val < 143016
            case pos =>
              have hir : i = (143015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143015
            case neg =>
              by_cases h : i.val < 143017
              case pos =>
                have hir : i = (143016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143016
              case neg =>
                have hir : i = (143017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143017
          case neg =>
            by_cases h : i.val < 143019
            case pos =>
              have hir : i = (143018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143018
            case neg =>
              by_cases h : i.val < 143020
              case pos =>
                have hir : i = (143019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143019
              case neg =>
                have hir : i = (143020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143020
        case neg =>
          by_cases h : i.val < 143024
          case pos =>
            by_cases h : i.val < 143022
            case pos =>
              have hir : i = (143021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143021
            case neg =>
              by_cases h : i.val < 143023
              case pos =>
                have hir : i = (143022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143022
              case neg =>
                have hir : i = (143023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143023
          case neg =>
            by_cases h : i.val < 143025
            case pos =>
              have hir : i = (143024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143024
            case neg =>
              by_cases h : i.val < 143026
              case pos =>
                have hir : i = (143025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143025
              case neg =>
                have hir : i = (143026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143026
      case neg =>
        by_cases h : i.val < 143033
        case pos =>
          by_cases h : i.val < 143030
          case pos =>
            by_cases h : i.val < 143028
            case pos =>
              have hir : i = (143027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143027
            case neg =>
              by_cases h : i.val < 143029
              case pos =>
                have hir : i = (143028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143028
              case neg =>
                have hir : i = (143029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143029
          case neg =>
            by_cases h : i.val < 143031
            case pos =>
              have hir : i = (143030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143030
            case neg =>
              by_cases h : i.val < 143032
              case pos =>
                have hir : i = (143031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143031
              case neg =>
                have hir : i = (143032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143032
        case neg =>
          by_cases h : i.val < 143036
          case pos =>
            by_cases h : i.val < 143034
            case pos =>
              have hir : i = (143033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143033
            case neg =>
              by_cases h : i.val < 143035
              case pos =>
                have hir : i = (143034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143034
              case neg =>
                have hir : i = (143035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143035
          case neg =>
            by_cases h : i.val < 143038
            case pos =>
              by_cases h : i.val < 143037
              case pos =>
                have hir : i = (143036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143036
              case neg =>
                have hir : i = (143037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143037
            case neg =>
              by_cases h : i.val < 143039
              case pos =>
                have hir : i = (143038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143038
              case neg =>
                have hir : i = (143039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I093

/-- The complete scalar relation interval [143040,143140). -/
theorem I094 (i : Fin 149155) (hlo : 143040 ≤ i.val) (hhi : i.val < 143140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 143090
  case pos =>
    by_cases h : i.val < 143065
    case pos =>
      by_cases h : i.val < 143052
      case pos =>
        by_cases h : i.val < 143046
        case pos =>
          by_cases h : i.val < 143043
          case pos =>
            by_cases h : i.val < 143041
            case pos =>
              have hir : i = (143040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143040
            case neg =>
              by_cases h : i.val < 143042
              case pos =>
                have hir : i = (143041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143041
              case neg =>
                have hir : i = (143042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143042
          case neg =>
            by_cases h : i.val < 143044
            case pos =>
              have hir : i = (143043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143043
            case neg =>
              by_cases h : i.val < 143045
              case pos =>
                have hir : i = (143044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143044
              case neg =>
                have hir : i = (143045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143045
        case neg =>
          by_cases h : i.val < 143049
          case pos =>
            by_cases h : i.val < 143047
            case pos =>
              have hir : i = (143046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143046
            case neg =>
              by_cases h : i.val < 143048
              case pos =>
                have hir : i = (143047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143047
              case neg =>
                have hir : i = (143048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143048
          case neg =>
            by_cases h : i.val < 143050
            case pos =>
              have hir : i = (143049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143049
            case neg =>
              by_cases h : i.val < 143051
              case pos =>
                have hir : i = (143050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143050
              case neg =>
                have hir : i = (143051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143051
      case neg =>
        by_cases h : i.val < 143058
        case pos =>
          by_cases h : i.val < 143055
          case pos =>
            by_cases h : i.val < 143053
            case pos =>
              have hir : i = (143052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143052
            case neg =>
              by_cases h : i.val < 143054
              case pos =>
                have hir : i = (143053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143053
              case neg =>
                have hir : i = (143054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143054
          case neg =>
            by_cases h : i.val < 143056
            case pos =>
              have hir : i = (143055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143055
            case neg =>
              by_cases h : i.val < 143057
              case pos =>
                have hir : i = (143056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143056
              case neg =>
                have hir : i = (143057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143057
        case neg =>
          by_cases h : i.val < 143061
          case pos =>
            by_cases h : i.val < 143059
            case pos =>
              have hir : i = (143058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143058
            case neg =>
              by_cases h : i.val < 143060
              case pos =>
                have hir : i = (143059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143059
              case neg =>
                have hir : i = (143060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143060
          case neg =>
            by_cases h : i.val < 143063
            case pos =>
              by_cases h : i.val < 143062
              case pos =>
                have hir : i = (143061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143061
              case neg =>
                have hir : i = (143062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143062
            case neg =>
              by_cases h : i.val < 143064
              case pos =>
                have hir : i = (143063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143063
              case neg =>
                have hir : i = (143064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143064
    case neg =>
      by_cases h : i.val < 143077
      case pos =>
        by_cases h : i.val < 143071
        case pos =>
          by_cases h : i.val < 143068
          case pos =>
            by_cases h : i.val < 143066
            case pos =>
              have hir : i = (143065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143065
            case neg =>
              by_cases h : i.val < 143067
              case pos =>
                have hir : i = (143066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143066
              case neg =>
                have hir : i = (143067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143067
          case neg =>
            by_cases h : i.val < 143069
            case pos =>
              have hir : i = (143068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143068
            case neg =>
              by_cases h : i.val < 143070
              case pos =>
                have hir : i = (143069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143069
              case neg =>
                have hir : i = (143070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143070
        case neg =>
          by_cases h : i.val < 143074
          case pos =>
            by_cases h : i.val < 143072
            case pos =>
              have hir : i = (143071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143071
            case neg =>
              by_cases h : i.val < 143073
              case pos =>
                have hir : i = (143072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143072
              case neg =>
                have hir : i = (143073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143073
          case neg =>
            by_cases h : i.val < 143075
            case pos =>
              have hir : i = (143074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143074
            case neg =>
              by_cases h : i.val < 143076
              case pos =>
                have hir : i = (143075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143075
              case neg =>
                have hir : i = (143076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143076
      case neg =>
        by_cases h : i.val < 143083
        case pos =>
          by_cases h : i.val < 143080
          case pos =>
            by_cases h : i.val < 143078
            case pos =>
              have hir : i = (143077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143077
            case neg =>
              by_cases h : i.val < 143079
              case pos =>
                have hir : i = (143078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143078
              case neg =>
                have hir : i = (143079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143079
          case neg =>
            by_cases h : i.val < 143081
            case pos =>
              have hir : i = (143080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143080
            case neg =>
              by_cases h : i.val < 143082
              case pos =>
                have hir : i = (143081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143081
              case neg =>
                have hir : i = (143082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143082
        case neg =>
          by_cases h : i.val < 143086
          case pos =>
            by_cases h : i.val < 143084
            case pos =>
              have hir : i = (143083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143083
            case neg =>
              by_cases h : i.val < 143085
              case pos =>
                have hir : i = (143084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143084
              case neg =>
                have hir : i = (143085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143085
          case neg =>
            by_cases h : i.val < 143088
            case pos =>
              by_cases h : i.val < 143087
              case pos =>
                have hir : i = (143086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143086
              case neg =>
                have hir : i = (143087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143087
            case neg =>
              by_cases h : i.val < 143089
              case pos =>
                have hir : i = (143088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143088
              case neg =>
                have hir : i = (143089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143089
  case neg =>
    by_cases h : i.val < 143115
    case pos =>
      by_cases h : i.val < 143102
      case pos =>
        by_cases h : i.val < 143096
        case pos =>
          by_cases h : i.val < 143093
          case pos =>
            by_cases h : i.val < 143091
            case pos =>
              have hir : i = (143090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143090
            case neg =>
              by_cases h : i.val < 143092
              case pos =>
                have hir : i = (143091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143091
              case neg =>
                have hir : i = (143092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143092
          case neg =>
            by_cases h : i.val < 143094
            case pos =>
              have hir : i = (143093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143093
            case neg =>
              by_cases h : i.val < 143095
              case pos =>
                have hir : i = (143094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143094
              case neg =>
                have hir : i = (143095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143095
        case neg =>
          by_cases h : i.val < 143099
          case pos =>
            by_cases h : i.val < 143097
            case pos =>
              have hir : i = (143096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143096
            case neg =>
              by_cases h : i.val < 143098
              case pos =>
                have hir : i = (143097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143097
              case neg =>
                have hir : i = (143098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143098
          case neg =>
            by_cases h : i.val < 143100
            case pos =>
              have hir : i = (143099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143099
            case neg =>
              by_cases h : i.val < 143101
              case pos =>
                have hir : i = (143100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143100
              case neg =>
                have hir : i = (143101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143101
      case neg =>
        by_cases h : i.val < 143108
        case pos =>
          by_cases h : i.val < 143105
          case pos =>
            by_cases h : i.val < 143103
            case pos =>
              have hir : i = (143102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143102
            case neg =>
              by_cases h : i.val < 143104
              case pos =>
                have hir : i = (143103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143103
              case neg =>
                have hir : i = (143104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143104
          case neg =>
            by_cases h : i.val < 143106
            case pos =>
              have hir : i = (143105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143105
            case neg =>
              by_cases h : i.val < 143107
              case pos =>
                have hir : i = (143106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143106
              case neg =>
                have hir : i = (143107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143107
        case neg =>
          by_cases h : i.val < 143111
          case pos =>
            by_cases h : i.val < 143109
            case pos =>
              have hir : i = (143108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143108
            case neg =>
              by_cases h : i.val < 143110
              case pos =>
                have hir : i = (143109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143109
              case neg =>
                have hir : i = (143110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143110
          case neg =>
            by_cases h : i.val < 143113
            case pos =>
              by_cases h : i.val < 143112
              case pos =>
                have hir : i = (143111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143111
              case neg =>
                have hir : i = (143112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143112
            case neg =>
              by_cases h : i.val < 143114
              case pos =>
                have hir : i = (143113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143113
              case neg =>
                have hir : i = (143114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143114
    case neg =>
      by_cases h : i.val < 143127
      case pos =>
        by_cases h : i.val < 143121
        case pos =>
          by_cases h : i.val < 143118
          case pos =>
            by_cases h : i.val < 143116
            case pos =>
              have hir : i = (143115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143115
            case neg =>
              by_cases h : i.val < 143117
              case pos =>
                have hir : i = (143116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143116
              case neg =>
                have hir : i = (143117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143117
          case neg =>
            by_cases h : i.val < 143119
            case pos =>
              have hir : i = (143118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143118
            case neg =>
              by_cases h : i.val < 143120
              case pos =>
                have hir : i = (143119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143119
              case neg =>
                have hir : i = (143120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143120
        case neg =>
          by_cases h : i.val < 143124
          case pos =>
            by_cases h : i.val < 143122
            case pos =>
              have hir : i = (143121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143121
            case neg =>
              by_cases h : i.val < 143123
              case pos =>
                have hir : i = (143122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143122
              case neg =>
                have hir : i = (143123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143123
          case neg =>
            by_cases h : i.val < 143125
            case pos =>
              have hir : i = (143124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143124
            case neg =>
              by_cases h : i.val < 143126
              case pos =>
                have hir : i = (143125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143125
              case neg =>
                have hir : i = (143126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143126
      case neg =>
        by_cases h : i.val < 143133
        case pos =>
          by_cases h : i.val < 143130
          case pos =>
            by_cases h : i.val < 143128
            case pos =>
              have hir : i = (143127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143127
            case neg =>
              by_cases h : i.val < 143129
              case pos =>
                have hir : i = (143128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143128
              case neg =>
                have hir : i = (143129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143129
          case neg =>
            by_cases h : i.val < 143131
            case pos =>
              have hir : i = (143130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143130
            case neg =>
              by_cases h : i.val < 143132
              case pos =>
                have hir : i = (143131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143131
              case neg =>
                have hir : i = (143132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143132
        case neg =>
          by_cases h : i.val < 143136
          case pos =>
            by_cases h : i.val < 143134
            case pos =>
              have hir : i = (143133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143133
            case neg =>
              by_cases h : i.val < 143135
              case pos =>
                have hir : i = (143134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143134
              case neg =>
                have hir : i = (143135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143135
          case neg =>
            by_cases h : i.val < 143138
            case pos =>
              by_cases h : i.val < 143137
              case pos =>
                have hir : i = (143136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143136
              case neg =>
                have hir : i = (143137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143137
            case neg =>
              by_cases h : i.val < 143139
              case pos =>
                have hir : i = (143138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143138
              case neg =>
                have hir : i = (143139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I094

/-- The complete scalar relation interval [143140,143240). -/
theorem I095 (i : Fin 149155) (hlo : 143140 ≤ i.val) (hhi : i.val < 143240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 143190
  case pos =>
    by_cases h : i.val < 143165
    case pos =>
      by_cases h : i.val < 143152
      case pos =>
        by_cases h : i.val < 143146
        case pos =>
          by_cases h : i.val < 143143
          case pos =>
            by_cases h : i.val < 143141
            case pos =>
              have hir : i = (143140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143140
            case neg =>
              by_cases h : i.val < 143142
              case pos =>
                have hir : i = (143141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143141
              case neg =>
                have hir : i = (143142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143142
          case neg =>
            by_cases h : i.val < 143144
            case pos =>
              have hir : i = (143143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143143
            case neg =>
              by_cases h : i.val < 143145
              case pos =>
                have hir : i = (143144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143144
              case neg =>
                have hir : i = (143145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143145
        case neg =>
          by_cases h : i.val < 143149
          case pos =>
            by_cases h : i.val < 143147
            case pos =>
              have hir : i = (143146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143146
            case neg =>
              by_cases h : i.val < 143148
              case pos =>
                have hir : i = (143147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143147
              case neg =>
                have hir : i = (143148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143148
          case neg =>
            by_cases h : i.val < 143150
            case pos =>
              have hir : i = (143149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143149
            case neg =>
              by_cases h : i.val < 143151
              case pos =>
                have hir : i = (143150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143150
              case neg =>
                have hir : i = (143151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143151
      case neg =>
        by_cases h : i.val < 143158
        case pos =>
          by_cases h : i.val < 143155
          case pos =>
            by_cases h : i.val < 143153
            case pos =>
              have hir : i = (143152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143152
            case neg =>
              by_cases h : i.val < 143154
              case pos =>
                have hir : i = (143153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143153
              case neg =>
                have hir : i = (143154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143154
          case neg =>
            by_cases h : i.val < 143156
            case pos =>
              have hir : i = (143155 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143155
            case neg =>
              by_cases h : i.val < 143157
              case pos =>
                have hir : i = (143156 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143156
              case neg =>
                have hir : i = (143157 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143157
        case neg =>
          by_cases h : i.val < 143161
          case pos =>
            by_cases h : i.val < 143159
            case pos =>
              have hir : i = (143158 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143158
            case neg =>
              by_cases h : i.val < 143160
              case pos =>
                have hir : i = (143159 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143159
              case neg =>
                have hir : i = (143160 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143160
          case neg =>
            by_cases h : i.val < 143163
            case pos =>
              by_cases h : i.val < 143162
              case pos =>
                have hir : i = (143161 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143161
              case neg =>
                have hir : i = (143162 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143162
            case neg =>
              by_cases h : i.val < 143164
              case pos =>
                have hir : i = (143163 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143163
              case neg =>
                have hir : i = (143164 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143164
    case neg =>
      by_cases h : i.val < 143177
      case pos =>
        by_cases h : i.val < 143171
        case pos =>
          by_cases h : i.val < 143168
          case pos =>
            by_cases h : i.val < 143166
            case pos =>
              have hir : i = (143165 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143165
            case neg =>
              by_cases h : i.val < 143167
              case pos =>
                have hir : i = (143166 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143166
              case neg =>
                have hir : i = (143167 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143167
          case neg =>
            by_cases h : i.val < 143169
            case pos =>
              have hir : i = (143168 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143168
            case neg =>
              by_cases h : i.val < 143170
              case pos =>
                have hir : i = (143169 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143169
              case neg =>
                have hir : i = (143170 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143170
        case neg =>
          by_cases h : i.val < 143174
          case pos =>
            by_cases h : i.val < 143172
            case pos =>
              have hir : i = (143171 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143171
            case neg =>
              by_cases h : i.val < 143173
              case pos =>
                have hir : i = (143172 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143172
              case neg =>
                have hir : i = (143173 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143173
          case neg =>
            by_cases h : i.val < 143175
            case pos =>
              have hir : i = (143174 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143174
            case neg =>
              by_cases h : i.val < 143176
              case pos =>
                have hir : i = (143175 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143175
              case neg =>
                have hir : i = (143176 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143176
      case neg =>
        by_cases h : i.val < 143183
        case pos =>
          by_cases h : i.val < 143180
          case pos =>
            by_cases h : i.val < 143178
            case pos =>
              have hir : i = (143177 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143177
            case neg =>
              by_cases h : i.val < 143179
              case pos =>
                have hir : i = (143178 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143178
              case neg =>
                have hir : i = (143179 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143179
          case neg =>
            by_cases h : i.val < 143181
            case pos =>
              have hir : i = (143180 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143180
            case neg =>
              by_cases h : i.val < 143182
              case pos =>
                have hir : i = (143181 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143181
              case neg =>
                have hir : i = (143182 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143182
        case neg =>
          by_cases h : i.val < 143186
          case pos =>
            by_cases h : i.val < 143184
            case pos =>
              have hir : i = (143183 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143183
            case neg =>
              by_cases h : i.val < 143185
              case pos =>
                have hir : i = (143184 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143184
              case neg =>
                have hir : i = (143185 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143185
          case neg =>
            by_cases h : i.val < 143188
            case pos =>
              by_cases h : i.val < 143187
              case pos =>
                have hir : i = (143186 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143186
              case neg =>
                have hir : i = (143187 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143187
            case neg =>
              by_cases h : i.val < 143189
              case pos =>
                have hir : i = (143188 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143188
              case neg =>
                have hir : i = (143189 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143189
  case neg =>
    by_cases h : i.val < 143215
    case pos =>
      by_cases h : i.val < 143202
      case pos =>
        by_cases h : i.val < 143196
        case pos =>
          by_cases h : i.val < 143193
          case pos =>
            by_cases h : i.val < 143191
            case pos =>
              have hir : i = (143190 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143190
            case neg =>
              by_cases h : i.val < 143192
              case pos =>
                have hir : i = (143191 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143191
              case neg =>
                have hir : i = (143192 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143192
          case neg =>
            by_cases h : i.val < 143194
            case pos =>
              have hir : i = (143193 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143193
            case neg =>
              by_cases h : i.val < 143195
              case pos =>
                have hir : i = (143194 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143194
              case neg =>
                have hir : i = (143195 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143195
        case neg =>
          by_cases h : i.val < 143199
          case pos =>
            by_cases h : i.val < 143197
            case pos =>
              have hir : i = (143196 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143196
            case neg =>
              by_cases h : i.val < 143198
              case pos =>
                have hir : i = (143197 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143197
              case neg =>
                have hir : i = (143198 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143198
          case neg =>
            by_cases h : i.val < 143200
            case pos =>
              have hir : i = (143199 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143199
            case neg =>
              by_cases h : i.val < 143201
              case pos =>
                have hir : i = (143200 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143200
              case neg =>
                have hir : i = (143201 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143201
      case neg =>
        by_cases h : i.val < 143208
        case pos =>
          by_cases h : i.val < 143205
          case pos =>
            by_cases h : i.val < 143203
            case pos =>
              have hir : i = (143202 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143202
            case neg =>
              by_cases h : i.val < 143204
              case pos =>
                have hir : i = (143203 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143203
              case neg =>
                have hir : i = (143204 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143204
          case neg =>
            by_cases h : i.val < 143206
            case pos =>
              have hir : i = (143205 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143205
            case neg =>
              by_cases h : i.val < 143207
              case pos =>
                have hir : i = (143206 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143206
              case neg =>
                have hir : i = (143207 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143207
        case neg =>
          by_cases h : i.val < 143211
          case pos =>
            by_cases h : i.val < 143209
            case pos =>
              have hir : i = (143208 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143208
            case neg =>
              by_cases h : i.val < 143210
              case pos =>
                have hir : i = (143209 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143209
              case neg =>
                have hir : i = (143210 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143210
          case neg =>
            by_cases h : i.val < 143213
            case pos =>
              by_cases h : i.val < 143212
              case pos =>
                have hir : i = (143211 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143211
              case neg =>
                have hir : i = (143212 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143212
            case neg =>
              by_cases h : i.val < 143214
              case pos =>
                have hir : i = (143213 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143213
              case neg =>
                have hir : i = (143214 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143214
    case neg =>
      by_cases h : i.val < 143227
      case pos =>
        by_cases h : i.val < 143221
        case pos =>
          by_cases h : i.val < 143218
          case pos =>
            by_cases h : i.val < 143216
            case pos =>
              have hir : i = (143215 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143215
            case neg =>
              by_cases h : i.val < 143217
              case pos =>
                have hir : i = (143216 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143216
              case neg =>
                have hir : i = (143217 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143217
          case neg =>
            by_cases h : i.val < 143219
            case pos =>
              have hir : i = (143218 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143218
            case neg =>
              by_cases h : i.val < 143220
              case pos =>
                have hir : i = (143219 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143219
              case neg =>
                have hir : i = (143220 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143220
        case neg =>
          by_cases h : i.val < 143224
          case pos =>
            by_cases h : i.val < 143222
            case pos =>
              have hir : i = (143221 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143221
            case neg =>
              by_cases h : i.val < 143223
              case pos =>
                have hir : i = (143222 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143222
              case neg =>
                have hir : i = (143223 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143223
          case neg =>
            by_cases h : i.val < 143225
            case pos =>
              have hir : i = (143224 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143224
            case neg =>
              by_cases h : i.val < 143226
              case pos =>
                have hir : i = (143225 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143225
              case neg =>
                have hir : i = (143226 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143226
      case neg =>
        by_cases h : i.val < 143233
        case pos =>
          by_cases h : i.val < 143230
          case pos =>
            by_cases h : i.val < 143228
            case pos =>
              have hir : i = (143227 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143227
            case neg =>
              by_cases h : i.val < 143229
              case pos =>
                have hir : i = (143228 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143228
              case neg =>
                have hir : i = (143229 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143229
          case neg =>
            by_cases h : i.val < 143231
            case pos =>
              have hir : i = (143230 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143230
            case neg =>
              by_cases h : i.val < 143232
              case pos =>
                have hir : i = (143231 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143231
              case neg =>
                have hir : i = (143232 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143232
        case neg =>
          by_cases h : i.val < 143236
          case pos =>
            by_cases h : i.val < 143234
            case pos =>
              have hir : i = (143233 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143233
            case neg =>
              by_cases h : i.val < 143235
              case pos =>
                have hir : i = (143234 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143234
              case neg =>
                have hir : i = (143235 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143235
          case neg =>
            by_cases h : i.val < 143238
            case pos =>
              by_cases h : i.val < 143237
              case pos =>
                have hir : i = (143236 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143236
              case neg =>
                have hir : i = (143237 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143237
            case neg =>
              by_cases h : i.val < 143239
              case pos =>
                have hir : i = (143238 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143238
              case neg =>
                have hir : i = (143239 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143239

#print axioms Elkies28.K28ScalarFactorization.Intervals.I095

/-- The complete scalar relation interval [143240,143340). -/
theorem I096 (i : Fin 149155) (hlo : 143240 ≤ i.val) (hhi : i.val < 143340) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 143290
  case pos =>
    by_cases h : i.val < 143265
    case pos =>
      by_cases h : i.val < 143252
      case pos =>
        by_cases h : i.val < 143246
        case pos =>
          by_cases h : i.val < 143243
          case pos =>
            by_cases h : i.val < 143241
            case pos =>
              have hir : i = (143240 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143240
            case neg =>
              by_cases h : i.val < 143242
              case pos =>
                have hir : i = (143241 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143241
              case neg =>
                have hir : i = (143242 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143242
          case neg =>
            by_cases h : i.val < 143244
            case pos =>
              have hir : i = (143243 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143243
            case neg =>
              by_cases h : i.val < 143245
              case pos =>
                have hir : i = (143244 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143244
              case neg =>
                have hir : i = (143245 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143245
        case neg =>
          by_cases h : i.val < 143249
          case pos =>
            by_cases h : i.val < 143247
            case pos =>
              have hir : i = (143246 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143246
            case neg =>
              by_cases h : i.val < 143248
              case pos =>
                have hir : i = (143247 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143247
              case neg =>
                have hir : i = (143248 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143248
          case neg =>
            by_cases h : i.val < 143250
            case pos =>
              have hir : i = (143249 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143249
            case neg =>
              by_cases h : i.val < 143251
              case pos =>
                have hir : i = (143250 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143250
              case neg =>
                have hir : i = (143251 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143251
      case neg =>
        by_cases h : i.val < 143258
        case pos =>
          by_cases h : i.val < 143255
          case pos =>
            by_cases h : i.val < 143253
            case pos =>
              have hir : i = (143252 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143252
            case neg =>
              by_cases h : i.val < 143254
              case pos =>
                have hir : i = (143253 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143253
              case neg =>
                have hir : i = (143254 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143254
          case neg =>
            by_cases h : i.val < 143256
            case pos =>
              have hir : i = (143255 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143255
            case neg =>
              by_cases h : i.val < 143257
              case pos =>
                have hir : i = (143256 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143256
              case neg =>
                have hir : i = (143257 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143257
        case neg =>
          by_cases h : i.val < 143261
          case pos =>
            by_cases h : i.val < 143259
            case pos =>
              have hir : i = (143258 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143258
            case neg =>
              by_cases h : i.val < 143260
              case pos =>
                have hir : i = (143259 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143259
              case neg =>
                have hir : i = (143260 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143260
          case neg =>
            by_cases h : i.val < 143263
            case pos =>
              by_cases h : i.val < 143262
              case pos =>
                have hir : i = (143261 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143261
              case neg =>
                have hir : i = (143262 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143262
            case neg =>
              by_cases h : i.val < 143264
              case pos =>
                have hir : i = (143263 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143263
              case neg =>
                have hir : i = (143264 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143264
    case neg =>
      by_cases h : i.val < 143277
      case pos =>
        by_cases h : i.val < 143271
        case pos =>
          by_cases h : i.val < 143268
          case pos =>
            by_cases h : i.val < 143266
            case pos =>
              have hir : i = (143265 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143265
            case neg =>
              by_cases h : i.val < 143267
              case pos =>
                have hir : i = (143266 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143266
              case neg =>
                have hir : i = (143267 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143267
          case neg =>
            by_cases h : i.val < 143269
            case pos =>
              have hir : i = (143268 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143268
            case neg =>
              by_cases h : i.val < 143270
              case pos =>
                have hir : i = (143269 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143269
              case neg =>
                have hir : i = (143270 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143270
        case neg =>
          by_cases h : i.val < 143274
          case pos =>
            by_cases h : i.val < 143272
            case pos =>
              have hir : i = (143271 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143271
            case neg =>
              by_cases h : i.val < 143273
              case pos =>
                have hir : i = (143272 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143272
              case neg =>
                have hir : i = (143273 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143273
          case neg =>
            by_cases h : i.val < 143275
            case pos =>
              have hir : i = (143274 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143274
            case neg =>
              by_cases h : i.val < 143276
              case pos =>
                have hir : i = (143275 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143275
              case neg =>
                have hir : i = (143276 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143276
      case neg =>
        by_cases h : i.val < 143283
        case pos =>
          by_cases h : i.val < 143280
          case pos =>
            by_cases h : i.val < 143278
            case pos =>
              have hir : i = (143277 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143277
            case neg =>
              by_cases h : i.val < 143279
              case pos =>
                have hir : i = (143278 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143278
              case neg =>
                have hir : i = (143279 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143279
          case neg =>
            by_cases h : i.val < 143281
            case pos =>
              have hir : i = (143280 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143280
            case neg =>
              by_cases h : i.val < 143282
              case pos =>
                have hir : i = (143281 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143281
              case neg =>
                have hir : i = (143282 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143282
        case neg =>
          by_cases h : i.val < 143286
          case pos =>
            by_cases h : i.val < 143284
            case pos =>
              have hir : i = (143283 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143283
            case neg =>
              by_cases h : i.val < 143285
              case pos =>
                have hir : i = (143284 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143284
              case neg =>
                have hir : i = (143285 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143285
          case neg =>
            by_cases h : i.val < 143288
            case pos =>
              by_cases h : i.val < 143287
              case pos =>
                have hir : i = (143286 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143286
              case neg =>
                have hir : i = (143287 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143287
            case neg =>
              by_cases h : i.val < 143289
              case pos =>
                have hir : i = (143288 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143288
              case neg =>
                have hir : i = (143289 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143289
  case neg =>
    by_cases h : i.val < 143315
    case pos =>
      by_cases h : i.val < 143302
      case pos =>
        by_cases h : i.val < 143296
        case pos =>
          by_cases h : i.val < 143293
          case pos =>
            by_cases h : i.val < 143291
            case pos =>
              have hir : i = (143290 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143290
            case neg =>
              by_cases h : i.val < 143292
              case pos =>
                have hir : i = (143291 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143291
              case neg =>
                have hir : i = (143292 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143292
          case neg =>
            by_cases h : i.val < 143294
            case pos =>
              have hir : i = (143293 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143293
            case neg =>
              by_cases h : i.val < 143295
              case pos =>
                have hir : i = (143294 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143294
              case neg =>
                have hir : i = (143295 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143295
        case neg =>
          by_cases h : i.val < 143299
          case pos =>
            by_cases h : i.val < 143297
            case pos =>
              have hir : i = (143296 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143296
            case neg =>
              by_cases h : i.val < 143298
              case pos =>
                have hir : i = (143297 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143297
              case neg =>
                have hir : i = (143298 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143298
          case neg =>
            by_cases h : i.val < 143300
            case pos =>
              have hir : i = (143299 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143299
            case neg =>
              by_cases h : i.val < 143301
              case pos =>
                have hir : i = (143300 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143300
              case neg =>
                have hir : i = (143301 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143301
      case neg =>
        by_cases h : i.val < 143308
        case pos =>
          by_cases h : i.val < 143305
          case pos =>
            by_cases h : i.val < 143303
            case pos =>
              have hir : i = (143302 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143302
            case neg =>
              by_cases h : i.val < 143304
              case pos =>
                have hir : i = (143303 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143303
              case neg =>
                have hir : i = (143304 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143304
          case neg =>
            by_cases h : i.val < 143306
            case pos =>
              have hir : i = (143305 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143305
            case neg =>
              by_cases h : i.val < 143307
              case pos =>
                have hir : i = (143306 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143306
              case neg =>
                have hir : i = (143307 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143307
        case neg =>
          by_cases h : i.val < 143311
          case pos =>
            by_cases h : i.val < 143309
            case pos =>
              have hir : i = (143308 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143308
            case neg =>
              by_cases h : i.val < 143310
              case pos =>
                have hir : i = (143309 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143309
              case neg =>
                have hir : i = (143310 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143310
          case neg =>
            by_cases h : i.val < 143313
            case pos =>
              by_cases h : i.val < 143312
              case pos =>
                have hir : i = (143311 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143311
              case neg =>
                have hir : i = (143312 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143312
            case neg =>
              by_cases h : i.val < 143314
              case pos =>
                have hir : i = (143313 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143313
              case neg =>
                have hir : i = (143314 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143314
    case neg =>
      by_cases h : i.val < 143327
      case pos =>
        by_cases h : i.val < 143321
        case pos =>
          by_cases h : i.val < 143318
          case pos =>
            by_cases h : i.val < 143316
            case pos =>
              have hir : i = (143315 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143315
            case neg =>
              by_cases h : i.val < 143317
              case pos =>
                have hir : i = (143316 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143316
              case neg =>
                have hir : i = (143317 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143317
          case neg =>
            by_cases h : i.val < 143319
            case pos =>
              have hir : i = (143318 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143318
            case neg =>
              by_cases h : i.val < 143320
              case pos =>
                have hir : i = (143319 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143319
              case neg =>
                have hir : i = (143320 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143320
        case neg =>
          by_cases h : i.val < 143324
          case pos =>
            by_cases h : i.val < 143322
            case pos =>
              have hir : i = (143321 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143321
            case neg =>
              by_cases h : i.val < 143323
              case pos =>
                have hir : i = (143322 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143322
              case neg =>
                have hir : i = (143323 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143323
          case neg =>
            by_cases h : i.val < 143325
            case pos =>
              have hir : i = (143324 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143324
            case neg =>
              by_cases h : i.val < 143326
              case pos =>
                have hir : i = (143325 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143325
              case neg =>
                have hir : i = (143326 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143326
      case neg =>
        by_cases h : i.val < 143333
        case pos =>
          by_cases h : i.val < 143330
          case pos =>
            by_cases h : i.val < 143328
            case pos =>
              have hir : i = (143327 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143327
            case neg =>
              by_cases h : i.val < 143329
              case pos =>
                have hir : i = (143328 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143328
              case neg =>
                have hir : i = (143329 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143329
          case neg =>
            by_cases h : i.val < 143331
            case pos =>
              have hir : i = (143330 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143330
            case neg =>
              by_cases h : i.val < 143332
              case pos =>
                have hir : i = (143331 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143331
              case neg =>
                have hir : i = (143332 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143332
        case neg =>
          by_cases h : i.val < 143336
          case pos =>
            by_cases h : i.val < 143334
            case pos =>
              have hir : i = (143333 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143333
            case neg =>
              by_cases h : i.val < 143335
              case pos =>
                have hir : i = (143334 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143334
              case neg =>
                have hir : i = (143335 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143335
          case neg =>
            by_cases h : i.val < 143338
            case pos =>
              by_cases h : i.val < 143337
              case pos =>
                have hir : i = (143336 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143336
              case neg =>
                have hir : i = (143337 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143337
            case neg =>
              by_cases h : i.val < 143339
              case pos =>
                have hir : i = (143338 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143338
              case neg =>
                have hir : i = (143339 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143339

#print axioms Elkies28.K28ScalarFactorization.Intervals.I096

/-- The complete scalar relation interval [143340,143440). -/
theorem I097 (i : Fin 149155) (hlo : 143340 ≤ i.val) (hhi : i.val < 143440) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 143390
  case pos =>
    by_cases h : i.val < 143365
    case pos =>
      by_cases h : i.val < 143352
      case pos =>
        by_cases h : i.val < 143346
        case pos =>
          by_cases h : i.val < 143343
          case pos =>
            by_cases h : i.val < 143341
            case pos =>
              have hir : i = (143340 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143340
            case neg =>
              by_cases h : i.val < 143342
              case pos =>
                have hir : i = (143341 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143341
              case neg =>
                have hir : i = (143342 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143342
          case neg =>
            by_cases h : i.val < 143344
            case pos =>
              have hir : i = (143343 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143343
            case neg =>
              by_cases h : i.val < 143345
              case pos =>
                have hir : i = (143344 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143344
              case neg =>
                have hir : i = (143345 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143345
        case neg =>
          by_cases h : i.val < 143349
          case pos =>
            by_cases h : i.val < 143347
            case pos =>
              have hir : i = (143346 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143346
            case neg =>
              by_cases h : i.val < 143348
              case pos =>
                have hir : i = (143347 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143347
              case neg =>
                have hir : i = (143348 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143348
          case neg =>
            by_cases h : i.val < 143350
            case pos =>
              have hir : i = (143349 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143349
            case neg =>
              by_cases h : i.val < 143351
              case pos =>
                have hir : i = (143350 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143350
              case neg =>
                have hir : i = (143351 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143351
      case neg =>
        by_cases h : i.val < 143358
        case pos =>
          by_cases h : i.val < 143355
          case pos =>
            by_cases h : i.val < 143353
            case pos =>
              have hir : i = (143352 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143352
            case neg =>
              by_cases h : i.val < 143354
              case pos =>
                have hir : i = (143353 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143353
              case neg =>
                have hir : i = (143354 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143354
          case neg =>
            by_cases h : i.val < 143356
            case pos =>
              have hir : i = (143355 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143355
            case neg =>
              by_cases h : i.val < 143357
              case pos =>
                have hir : i = (143356 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143356
              case neg =>
                have hir : i = (143357 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143357
        case neg =>
          by_cases h : i.val < 143361
          case pos =>
            by_cases h : i.val < 143359
            case pos =>
              have hir : i = (143358 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143358
            case neg =>
              by_cases h : i.val < 143360
              case pos =>
                have hir : i = (143359 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143359
              case neg =>
                have hir : i = (143360 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143360
          case neg =>
            by_cases h : i.val < 143363
            case pos =>
              by_cases h : i.val < 143362
              case pos =>
                have hir : i = (143361 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143361
              case neg =>
                have hir : i = (143362 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143362
            case neg =>
              by_cases h : i.val < 143364
              case pos =>
                have hir : i = (143363 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143363
              case neg =>
                have hir : i = (143364 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143364
    case neg =>
      by_cases h : i.val < 143377
      case pos =>
        by_cases h : i.val < 143371
        case pos =>
          by_cases h : i.val < 143368
          case pos =>
            by_cases h : i.val < 143366
            case pos =>
              have hir : i = (143365 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143365
            case neg =>
              by_cases h : i.val < 143367
              case pos =>
                have hir : i = (143366 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143366
              case neg =>
                have hir : i = (143367 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143367
          case neg =>
            by_cases h : i.val < 143369
            case pos =>
              have hir : i = (143368 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143368
            case neg =>
              by_cases h : i.val < 143370
              case pos =>
                have hir : i = (143369 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143369
              case neg =>
                have hir : i = (143370 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143370
        case neg =>
          by_cases h : i.val < 143374
          case pos =>
            by_cases h : i.val < 143372
            case pos =>
              have hir : i = (143371 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143371
            case neg =>
              by_cases h : i.val < 143373
              case pos =>
                have hir : i = (143372 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143372
              case neg =>
                have hir : i = (143373 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143373
          case neg =>
            by_cases h : i.val < 143375
            case pos =>
              have hir : i = (143374 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143374
            case neg =>
              by_cases h : i.val < 143376
              case pos =>
                have hir : i = (143375 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143375
              case neg =>
                have hir : i = (143376 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143376
      case neg =>
        by_cases h : i.val < 143383
        case pos =>
          by_cases h : i.val < 143380
          case pos =>
            by_cases h : i.val < 143378
            case pos =>
              have hir : i = (143377 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143377
            case neg =>
              by_cases h : i.val < 143379
              case pos =>
                have hir : i = (143378 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143378
              case neg =>
                have hir : i = (143379 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143379
          case neg =>
            by_cases h : i.val < 143381
            case pos =>
              have hir : i = (143380 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143380
            case neg =>
              by_cases h : i.val < 143382
              case pos =>
                have hir : i = (143381 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143381
              case neg =>
                have hir : i = (143382 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143382
        case neg =>
          by_cases h : i.val < 143386
          case pos =>
            by_cases h : i.val < 143384
            case pos =>
              have hir : i = (143383 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143383
            case neg =>
              by_cases h : i.val < 143385
              case pos =>
                have hir : i = (143384 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143384
              case neg =>
                have hir : i = (143385 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143385
          case neg =>
            by_cases h : i.val < 143388
            case pos =>
              by_cases h : i.val < 143387
              case pos =>
                have hir : i = (143386 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143386
              case neg =>
                have hir : i = (143387 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143387
            case neg =>
              by_cases h : i.val < 143389
              case pos =>
                have hir : i = (143388 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143388
              case neg =>
                have hir : i = (143389 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143389
  case neg =>
    by_cases h : i.val < 143415
    case pos =>
      by_cases h : i.val < 143402
      case pos =>
        by_cases h : i.val < 143396
        case pos =>
          by_cases h : i.val < 143393
          case pos =>
            by_cases h : i.val < 143391
            case pos =>
              have hir : i = (143390 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143390
            case neg =>
              by_cases h : i.val < 143392
              case pos =>
                have hir : i = (143391 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143391
              case neg =>
                have hir : i = (143392 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143392
          case neg =>
            by_cases h : i.val < 143394
            case pos =>
              have hir : i = (143393 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143393
            case neg =>
              by_cases h : i.val < 143395
              case pos =>
                have hir : i = (143394 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143394
              case neg =>
                have hir : i = (143395 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143395
        case neg =>
          by_cases h : i.val < 143399
          case pos =>
            by_cases h : i.val < 143397
            case pos =>
              have hir : i = (143396 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143396
            case neg =>
              by_cases h : i.val < 143398
              case pos =>
                have hir : i = (143397 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143397
              case neg =>
                have hir : i = (143398 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143398
          case neg =>
            by_cases h : i.val < 143400
            case pos =>
              have hir : i = (143399 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143399
            case neg =>
              by_cases h : i.val < 143401
              case pos =>
                have hir : i = (143400 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143400
              case neg =>
                have hir : i = (143401 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143401
      case neg =>
        by_cases h : i.val < 143408
        case pos =>
          by_cases h : i.val < 143405
          case pos =>
            by_cases h : i.val < 143403
            case pos =>
              have hir : i = (143402 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143402
            case neg =>
              by_cases h : i.val < 143404
              case pos =>
                have hir : i = (143403 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143403
              case neg =>
                have hir : i = (143404 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143404
          case neg =>
            by_cases h : i.val < 143406
            case pos =>
              have hir : i = (143405 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143405
            case neg =>
              by_cases h : i.val < 143407
              case pos =>
                have hir : i = (143406 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143406
              case neg =>
                have hir : i = (143407 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143407
        case neg =>
          by_cases h : i.val < 143411
          case pos =>
            by_cases h : i.val < 143409
            case pos =>
              have hir : i = (143408 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143408
            case neg =>
              by_cases h : i.val < 143410
              case pos =>
                have hir : i = (143409 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143409
              case neg =>
                have hir : i = (143410 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143410
          case neg =>
            by_cases h : i.val < 143413
            case pos =>
              by_cases h : i.val < 143412
              case pos =>
                have hir : i = (143411 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143411
              case neg =>
                have hir : i = (143412 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143412
            case neg =>
              by_cases h : i.val < 143414
              case pos =>
                have hir : i = (143413 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143413
              case neg =>
                have hir : i = (143414 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143414
    case neg =>
      by_cases h : i.val < 143427
      case pos =>
        by_cases h : i.val < 143421
        case pos =>
          by_cases h : i.val < 143418
          case pos =>
            by_cases h : i.val < 143416
            case pos =>
              have hir : i = (143415 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143415
            case neg =>
              by_cases h : i.val < 143417
              case pos =>
                have hir : i = (143416 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143416
              case neg =>
                have hir : i = (143417 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143417
          case neg =>
            by_cases h : i.val < 143419
            case pos =>
              have hir : i = (143418 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143418
            case neg =>
              by_cases h : i.val < 143420
              case pos =>
                have hir : i = (143419 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143419
              case neg =>
                have hir : i = (143420 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143420
        case neg =>
          by_cases h : i.val < 143424
          case pos =>
            by_cases h : i.val < 143422
            case pos =>
              have hir : i = (143421 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143421
            case neg =>
              by_cases h : i.val < 143423
              case pos =>
                have hir : i = (143422 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143422
              case neg =>
                have hir : i = (143423 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143423
          case neg =>
            by_cases h : i.val < 143425
            case pos =>
              have hir : i = (143424 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143424
            case neg =>
              by_cases h : i.val < 143426
              case pos =>
                have hir : i = (143425 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143425
              case neg =>
                have hir : i = (143426 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143426
      case neg =>
        by_cases h : i.val < 143433
        case pos =>
          by_cases h : i.val < 143430
          case pos =>
            by_cases h : i.val < 143428
            case pos =>
              have hir : i = (143427 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143427
            case neg =>
              by_cases h : i.val < 143429
              case pos =>
                have hir : i = (143428 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143428
              case neg =>
                have hir : i = (143429 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143429
          case neg =>
            by_cases h : i.val < 143431
            case pos =>
              have hir : i = (143430 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143430
            case neg =>
              by_cases h : i.val < 143432
              case pos =>
                have hir : i = (143431 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143431
              case neg =>
                have hir : i = (143432 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143432
        case neg =>
          by_cases h : i.val < 143436
          case pos =>
            by_cases h : i.val < 143434
            case pos =>
              have hir : i = (143433 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143433
            case neg =>
              by_cases h : i.val < 143435
              case pos =>
                have hir : i = (143434 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143434
              case neg =>
                have hir : i = (143435 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143435
          case neg =>
            by_cases h : i.val < 143438
            case pos =>
              by_cases h : i.val < 143437
              case pos =>
                have hir : i = (143436 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143436
              case neg =>
                have hir : i = (143437 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143437
            case neg =>
              by_cases h : i.val < 143439
              case pos =>
                have hir : i = (143438 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143438
              case neg =>
                have hir : i = (143439 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143439

#print axioms Elkies28.K28ScalarFactorization.Intervals.I097

/-- The complete scalar relation interval [143440,143540). -/
theorem I098 (i : Fin 149155) (hlo : 143440 ≤ i.val) (hhi : i.val < 143540) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 143490
  case pos =>
    by_cases h : i.val < 143465
    case pos =>
      by_cases h : i.val < 143452
      case pos =>
        by_cases h : i.val < 143446
        case pos =>
          by_cases h : i.val < 143443
          case pos =>
            by_cases h : i.val < 143441
            case pos =>
              have hir : i = (143440 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143440
            case neg =>
              by_cases h : i.val < 143442
              case pos =>
                have hir : i = (143441 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143441
              case neg =>
                have hir : i = (143442 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143442
          case neg =>
            by_cases h : i.val < 143444
            case pos =>
              have hir : i = (143443 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143443
            case neg =>
              by_cases h : i.val < 143445
              case pos =>
                have hir : i = (143444 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143444
              case neg =>
                have hir : i = (143445 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143445
        case neg =>
          by_cases h : i.val < 143449
          case pos =>
            by_cases h : i.val < 143447
            case pos =>
              have hir : i = (143446 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143446
            case neg =>
              by_cases h : i.val < 143448
              case pos =>
                have hir : i = (143447 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143447
              case neg =>
                have hir : i = (143448 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143448
          case neg =>
            by_cases h : i.val < 143450
            case pos =>
              have hir : i = (143449 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143449
            case neg =>
              by_cases h : i.val < 143451
              case pos =>
                have hir : i = (143450 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143450
              case neg =>
                have hir : i = (143451 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143451
      case neg =>
        by_cases h : i.val < 143458
        case pos =>
          by_cases h : i.val < 143455
          case pos =>
            by_cases h : i.val < 143453
            case pos =>
              have hir : i = (143452 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143452
            case neg =>
              by_cases h : i.val < 143454
              case pos =>
                have hir : i = (143453 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143453
              case neg =>
                have hir : i = (143454 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143454
          case neg =>
            by_cases h : i.val < 143456
            case pos =>
              have hir : i = (143455 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143455
            case neg =>
              by_cases h : i.val < 143457
              case pos =>
                have hir : i = (143456 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143456
              case neg =>
                have hir : i = (143457 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143457
        case neg =>
          by_cases h : i.val < 143461
          case pos =>
            by_cases h : i.val < 143459
            case pos =>
              have hir : i = (143458 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143458
            case neg =>
              by_cases h : i.val < 143460
              case pos =>
                have hir : i = (143459 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143459
              case neg =>
                have hir : i = (143460 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143460
          case neg =>
            by_cases h : i.val < 143463
            case pos =>
              by_cases h : i.val < 143462
              case pos =>
                have hir : i = (143461 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143461
              case neg =>
                have hir : i = (143462 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143462
            case neg =>
              by_cases h : i.val < 143464
              case pos =>
                have hir : i = (143463 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143463
              case neg =>
                have hir : i = (143464 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143464
    case neg =>
      by_cases h : i.val < 143477
      case pos =>
        by_cases h : i.val < 143471
        case pos =>
          by_cases h : i.val < 143468
          case pos =>
            by_cases h : i.val < 143466
            case pos =>
              have hir : i = (143465 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143465
            case neg =>
              by_cases h : i.val < 143467
              case pos =>
                have hir : i = (143466 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143466
              case neg =>
                have hir : i = (143467 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143467
          case neg =>
            by_cases h : i.val < 143469
            case pos =>
              have hir : i = (143468 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143468
            case neg =>
              by_cases h : i.val < 143470
              case pos =>
                have hir : i = (143469 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143469
              case neg =>
                have hir : i = (143470 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143470
        case neg =>
          by_cases h : i.val < 143474
          case pos =>
            by_cases h : i.val < 143472
            case pos =>
              have hir : i = (143471 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143471
            case neg =>
              by_cases h : i.val < 143473
              case pos =>
                have hir : i = (143472 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143472
              case neg =>
                have hir : i = (143473 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143473
          case neg =>
            by_cases h : i.val < 143475
            case pos =>
              have hir : i = (143474 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143474
            case neg =>
              by_cases h : i.val < 143476
              case pos =>
                have hir : i = (143475 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143475
              case neg =>
                have hir : i = (143476 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143476
      case neg =>
        by_cases h : i.val < 143483
        case pos =>
          by_cases h : i.val < 143480
          case pos =>
            by_cases h : i.val < 143478
            case pos =>
              have hir : i = (143477 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143477
            case neg =>
              by_cases h : i.val < 143479
              case pos =>
                have hir : i = (143478 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143478
              case neg =>
                have hir : i = (143479 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143479
          case neg =>
            by_cases h : i.val < 143481
            case pos =>
              have hir : i = (143480 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143480
            case neg =>
              by_cases h : i.val < 143482
              case pos =>
                have hir : i = (143481 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143481
              case neg =>
                have hir : i = (143482 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143482
        case neg =>
          by_cases h : i.val < 143486
          case pos =>
            by_cases h : i.val < 143484
            case pos =>
              have hir : i = (143483 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143483
            case neg =>
              by_cases h : i.val < 143485
              case pos =>
                have hir : i = (143484 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143484
              case neg =>
                have hir : i = (143485 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143485
          case neg =>
            by_cases h : i.val < 143488
            case pos =>
              by_cases h : i.val < 143487
              case pos =>
                have hir : i = (143486 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143486
              case neg =>
                have hir : i = (143487 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143487
            case neg =>
              by_cases h : i.val < 143489
              case pos =>
                have hir : i = (143488 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143488
              case neg =>
                have hir : i = (143489 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143489
  case neg =>
    by_cases h : i.val < 143515
    case pos =>
      by_cases h : i.val < 143502
      case pos =>
        by_cases h : i.val < 143496
        case pos =>
          by_cases h : i.val < 143493
          case pos =>
            by_cases h : i.val < 143491
            case pos =>
              have hir : i = (143490 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143490
            case neg =>
              by_cases h : i.val < 143492
              case pos =>
                have hir : i = (143491 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143491
              case neg =>
                have hir : i = (143492 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143492
          case neg =>
            by_cases h : i.val < 143494
            case pos =>
              have hir : i = (143493 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143493
            case neg =>
              by_cases h : i.val < 143495
              case pos =>
                have hir : i = (143494 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143494
              case neg =>
                have hir : i = (143495 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143495
        case neg =>
          by_cases h : i.val < 143499
          case pos =>
            by_cases h : i.val < 143497
            case pos =>
              have hir : i = (143496 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143496
            case neg =>
              by_cases h : i.val < 143498
              case pos =>
                have hir : i = (143497 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143497
              case neg =>
                have hir : i = (143498 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143498
          case neg =>
            by_cases h : i.val < 143500
            case pos =>
              have hir : i = (143499 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143499
            case neg =>
              by_cases h : i.val < 143501
              case pos =>
                have hir : i = (143500 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143500
              case neg =>
                have hir : i = (143501 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143501
      case neg =>
        by_cases h : i.val < 143508
        case pos =>
          by_cases h : i.val < 143505
          case pos =>
            by_cases h : i.val < 143503
            case pos =>
              have hir : i = (143502 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143502
            case neg =>
              by_cases h : i.val < 143504
              case pos =>
                have hir : i = (143503 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143503
              case neg =>
                have hir : i = (143504 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143504
          case neg =>
            by_cases h : i.val < 143506
            case pos =>
              have hir : i = (143505 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143505
            case neg =>
              by_cases h : i.val < 143507
              case pos =>
                have hir : i = (143506 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143506
              case neg =>
                have hir : i = (143507 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143507
        case neg =>
          by_cases h : i.val < 143511
          case pos =>
            by_cases h : i.val < 143509
            case pos =>
              have hir : i = (143508 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143508
            case neg =>
              by_cases h : i.val < 143510
              case pos =>
                have hir : i = (143509 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143509
              case neg =>
                have hir : i = (143510 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143510
          case neg =>
            by_cases h : i.val < 143513
            case pos =>
              by_cases h : i.val < 143512
              case pos =>
                have hir : i = (143511 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143511
              case neg =>
                have hir : i = (143512 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143512
            case neg =>
              by_cases h : i.val < 143514
              case pos =>
                have hir : i = (143513 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143513
              case neg =>
                have hir : i = (143514 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143514
    case neg =>
      by_cases h : i.val < 143527
      case pos =>
        by_cases h : i.val < 143521
        case pos =>
          by_cases h : i.val < 143518
          case pos =>
            by_cases h : i.val < 143516
            case pos =>
              have hir : i = (143515 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143515
            case neg =>
              by_cases h : i.val < 143517
              case pos =>
                have hir : i = (143516 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143516
              case neg =>
                have hir : i = (143517 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143517
          case neg =>
            by_cases h : i.val < 143519
            case pos =>
              have hir : i = (143518 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143518
            case neg =>
              by_cases h : i.val < 143520
              case pos =>
                have hir : i = (143519 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143519
              case neg =>
                have hir : i = (143520 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143520
        case neg =>
          by_cases h : i.val < 143524
          case pos =>
            by_cases h : i.val < 143522
            case pos =>
              have hir : i = (143521 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143521
            case neg =>
              by_cases h : i.val < 143523
              case pos =>
                have hir : i = (143522 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143522
              case neg =>
                have hir : i = (143523 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143523
          case neg =>
            by_cases h : i.val < 143525
            case pos =>
              have hir : i = (143524 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143524
            case neg =>
              by_cases h : i.val < 143526
              case pos =>
                have hir : i = (143525 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143525
              case neg =>
                have hir : i = (143526 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143526
      case neg =>
        by_cases h : i.val < 143533
        case pos =>
          by_cases h : i.val < 143530
          case pos =>
            by_cases h : i.val < 143528
            case pos =>
              have hir : i = (143527 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143527
            case neg =>
              by_cases h : i.val < 143529
              case pos =>
                have hir : i = (143528 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143528
              case neg =>
                have hir : i = (143529 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143529
          case neg =>
            by_cases h : i.val < 143531
            case pos =>
              have hir : i = (143530 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143530
            case neg =>
              by_cases h : i.val < 143532
              case pos =>
                have hir : i = (143531 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143531
              case neg =>
                have hir : i = (143532 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143532
        case neg =>
          by_cases h : i.val < 143536
          case pos =>
            by_cases h : i.val < 143534
            case pos =>
              have hir : i = (143533 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143533
            case neg =>
              by_cases h : i.val < 143535
              case pos =>
                have hir : i = (143534 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143534
              case neg =>
                have hir : i = (143535 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143535
          case neg =>
            by_cases h : i.val < 143538
            case pos =>
              by_cases h : i.val < 143537
              case pos =>
                have hir : i = (143536 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143536
              case neg =>
                have hir : i = (143537 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143537
            case neg =>
              by_cases h : i.val < 143539
              case pos =>
                have hir : i = (143538 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143538
              case neg =>
                have hir : i = (143539 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143539

#print axioms Elkies28.K28ScalarFactorization.Intervals.I098

/-- The complete scalar relation interval [143540,143640). -/
theorem I099 (i : Fin 149155) (hlo : 143540 ≤ i.val) (hhi : i.val < 143640) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 143590
  case pos =>
    by_cases h : i.val < 143565
    case pos =>
      by_cases h : i.val < 143552
      case pos =>
        by_cases h : i.val < 143546
        case pos =>
          by_cases h : i.val < 143543
          case pos =>
            by_cases h : i.val < 143541
            case pos =>
              have hir : i = (143540 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143540
            case neg =>
              by_cases h : i.val < 143542
              case pos =>
                have hir : i = (143541 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143541
              case neg =>
                have hir : i = (143542 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143542
          case neg =>
            by_cases h : i.val < 143544
            case pos =>
              have hir : i = (143543 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143543
            case neg =>
              by_cases h : i.val < 143545
              case pos =>
                have hir : i = (143544 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143544
              case neg =>
                have hir : i = (143545 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143545
        case neg =>
          by_cases h : i.val < 143549
          case pos =>
            by_cases h : i.val < 143547
            case pos =>
              have hir : i = (143546 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143546
            case neg =>
              by_cases h : i.val < 143548
              case pos =>
                have hir : i = (143547 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143547
              case neg =>
                have hir : i = (143548 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143548
          case neg =>
            by_cases h : i.val < 143550
            case pos =>
              have hir : i = (143549 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143549
            case neg =>
              by_cases h : i.val < 143551
              case pos =>
                have hir : i = (143550 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143550
              case neg =>
                have hir : i = (143551 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143551
      case neg =>
        by_cases h : i.val < 143558
        case pos =>
          by_cases h : i.val < 143555
          case pos =>
            by_cases h : i.val < 143553
            case pos =>
              have hir : i = (143552 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143552
            case neg =>
              by_cases h : i.val < 143554
              case pos =>
                have hir : i = (143553 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143553
              case neg =>
                have hir : i = (143554 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143554
          case neg =>
            by_cases h : i.val < 143556
            case pos =>
              have hir : i = (143555 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143555
            case neg =>
              by_cases h : i.val < 143557
              case pos =>
                have hir : i = (143556 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143556
              case neg =>
                have hir : i = (143557 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143557
        case neg =>
          by_cases h : i.val < 143561
          case pos =>
            by_cases h : i.val < 143559
            case pos =>
              have hir : i = (143558 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143558
            case neg =>
              by_cases h : i.val < 143560
              case pos =>
                have hir : i = (143559 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143559
              case neg =>
                have hir : i = (143560 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143560
          case neg =>
            by_cases h : i.val < 143563
            case pos =>
              by_cases h : i.val < 143562
              case pos =>
                have hir : i = (143561 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143561
              case neg =>
                have hir : i = (143562 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143562
            case neg =>
              by_cases h : i.val < 143564
              case pos =>
                have hir : i = (143563 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143563
              case neg =>
                have hir : i = (143564 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143564
    case neg =>
      by_cases h : i.val < 143577
      case pos =>
        by_cases h : i.val < 143571
        case pos =>
          by_cases h : i.val < 143568
          case pos =>
            by_cases h : i.val < 143566
            case pos =>
              have hir : i = (143565 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143565
            case neg =>
              by_cases h : i.val < 143567
              case pos =>
                have hir : i = (143566 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143566
              case neg =>
                have hir : i = (143567 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143567
          case neg =>
            by_cases h : i.val < 143569
            case pos =>
              have hir : i = (143568 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143568
            case neg =>
              by_cases h : i.val < 143570
              case pos =>
                have hir : i = (143569 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143569
              case neg =>
                have hir : i = (143570 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143570
        case neg =>
          by_cases h : i.val < 143574
          case pos =>
            by_cases h : i.val < 143572
            case pos =>
              have hir : i = (143571 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143571
            case neg =>
              by_cases h : i.val < 143573
              case pos =>
                have hir : i = (143572 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143572
              case neg =>
                have hir : i = (143573 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143573
          case neg =>
            by_cases h : i.val < 143575
            case pos =>
              have hir : i = (143574 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143574
            case neg =>
              by_cases h : i.val < 143576
              case pos =>
                have hir : i = (143575 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143575
              case neg =>
                have hir : i = (143576 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143576
      case neg =>
        by_cases h : i.val < 143583
        case pos =>
          by_cases h : i.val < 143580
          case pos =>
            by_cases h : i.val < 143578
            case pos =>
              have hir : i = (143577 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143577
            case neg =>
              by_cases h : i.val < 143579
              case pos =>
                have hir : i = (143578 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143578
              case neg =>
                have hir : i = (143579 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143579
          case neg =>
            by_cases h : i.val < 143581
            case pos =>
              have hir : i = (143580 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143580
            case neg =>
              by_cases h : i.val < 143582
              case pos =>
                have hir : i = (143581 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143581
              case neg =>
                have hir : i = (143582 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143582
        case neg =>
          by_cases h : i.val < 143586
          case pos =>
            by_cases h : i.val < 143584
            case pos =>
              have hir : i = (143583 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143583
            case neg =>
              by_cases h : i.val < 143585
              case pos =>
                have hir : i = (143584 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143584
              case neg =>
                have hir : i = (143585 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143585
          case neg =>
            by_cases h : i.val < 143588
            case pos =>
              by_cases h : i.val < 143587
              case pos =>
                have hir : i = (143586 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143586
              case neg =>
                have hir : i = (143587 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143587
            case neg =>
              by_cases h : i.val < 143589
              case pos =>
                have hir : i = (143588 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143588
              case neg =>
                have hir : i = (143589 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143589
  case neg =>
    by_cases h : i.val < 143615
    case pos =>
      by_cases h : i.val < 143602
      case pos =>
        by_cases h : i.val < 143596
        case pos =>
          by_cases h : i.val < 143593
          case pos =>
            by_cases h : i.val < 143591
            case pos =>
              have hir : i = (143590 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143590
            case neg =>
              by_cases h : i.val < 143592
              case pos =>
                have hir : i = (143591 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143591
              case neg =>
                have hir : i = (143592 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143592
          case neg =>
            by_cases h : i.val < 143594
            case pos =>
              have hir : i = (143593 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143593
            case neg =>
              by_cases h : i.val < 143595
              case pos =>
                have hir : i = (143594 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143594
              case neg =>
                have hir : i = (143595 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143595
        case neg =>
          by_cases h : i.val < 143599
          case pos =>
            by_cases h : i.val < 143597
            case pos =>
              have hir : i = (143596 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143596
            case neg =>
              by_cases h : i.val < 143598
              case pos =>
                have hir : i = (143597 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143597
              case neg =>
                have hir : i = (143598 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143598
          case neg =>
            by_cases h : i.val < 143600
            case pos =>
              have hir : i = (143599 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143599
            case neg =>
              by_cases h : i.val < 143601
              case pos =>
                have hir : i = (143600 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143600
              case neg =>
                have hir : i = (143601 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143601
      case neg =>
        by_cases h : i.val < 143608
        case pos =>
          by_cases h : i.val < 143605
          case pos =>
            by_cases h : i.val < 143603
            case pos =>
              have hir : i = (143602 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143602
            case neg =>
              by_cases h : i.val < 143604
              case pos =>
                have hir : i = (143603 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143603
              case neg =>
                have hir : i = (143604 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143604
          case neg =>
            by_cases h : i.val < 143606
            case pos =>
              have hir : i = (143605 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143605
            case neg =>
              by_cases h : i.val < 143607
              case pos =>
                have hir : i = (143606 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143606
              case neg =>
                have hir : i = (143607 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143607
        case neg =>
          by_cases h : i.val < 143611
          case pos =>
            by_cases h : i.val < 143609
            case pos =>
              have hir : i = (143608 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143608
            case neg =>
              by_cases h : i.val < 143610
              case pos =>
                have hir : i = (143609 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143609
              case neg =>
                have hir : i = (143610 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143610
          case neg =>
            by_cases h : i.val < 143613
            case pos =>
              by_cases h : i.val < 143612
              case pos =>
                have hir : i = (143611 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143611
              case neg =>
                have hir : i = (143612 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143612
            case neg =>
              by_cases h : i.val < 143614
              case pos =>
                have hir : i = (143613 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143613
              case neg =>
                have hir : i = (143614 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143614
    case neg =>
      by_cases h : i.val < 143627
      case pos =>
        by_cases h : i.val < 143621
        case pos =>
          by_cases h : i.val < 143618
          case pos =>
            by_cases h : i.val < 143616
            case pos =>
              have hir : i = (143615 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143615
            case neg =>
              by_cases h : i.val < 143617
              case pos =>
                have hir : i = (143616 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143616
              case neg =>
                have hir : i = (143617 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143617
          case neg =>
            by_cases h : i.val < 143619
            case pos =>
              have hir : i = (143618 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143618
            case neg =>
              by_cases h : i.val < 143620
              case pos =>
                have hir : i = (143619 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143619
              case neg =>
                have hir : i = (143620 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143620
        case neg =>
          by_cases h : i.val < 143624
          case pos =>
            by_cases h : i.val < 143622
            case pos =>
              have hir : i = (143621 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143621
            case neg =>
              by_cases h : i.val < 143623
              case pos =>
                have hir : i = (143622 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143622
              case neg =>
                have hir : i = (143623 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143623
          case neg =>
            by_cases h : i.val < 143625
            case pos =>
              have hir : i = (143624 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143624
            case neg =>
              by_cases h : i.val < 143626
              case pos =>
                have hir : i = (143625 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143625
              case neg =>
                have hir : i = (143626 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143626
      case neg =>
        by_cases h : i.val < 143633
        case pos =>
          by_cases h : i.val < 143630
          case pos =>
            by_cases h : i.val < 143628
            case pos =>
              have hir : i = (143627 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143627
            case neg =>
              by_cases h : i.val < 143629
              case pos =>
                have hir : i = (143628 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143628
              case neg =>
                have hir : i = (143629 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143629
          case neg =>
            by_cases h : i.val < 143631
            case pos =>
              have hir : i = (143630 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143630
            case neg =>
              by_cases h : i.val < 143632
              case pos =>
                have hir : i = (143631 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143631
              case neg =>
                have hir : i = (143632 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143632
        case neg =>
          by_cases h : i.val < 143636
          case pos =>
            by_cases h : i.val < 143634
            case pos =>
              have hir : i = (143633 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_143633
            case neg =>
              by_cases h : i.val < 143635
              case pos =>
                have hir : i = (143634 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143634
              case neg =>
                have hir : i = (143635 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143635
          case neg =>
            by_cases h : i.val < 143638
            case pos =>
              by_cases h : i.val < 143637
              case pos =>
                have hir : i = (143636 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143636
              case neg =>
                have hir : i = (143637 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143637
            case neg =>
              by_cases h : i.val < 143639
              case pos =>
                have hir : i = (143638 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143638
              case neg =>
                have hir : i = (143639 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_143639

#print axioms Elkies28.K28ScalarFactorization.Intervals.I099

end Elkies28.K28ScalarFactorization.Intervals
