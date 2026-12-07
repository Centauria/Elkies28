import ScalarShards.G150
import ScalarRows.H150
import ScalarRows.H151
import ScalarRows.H152
import ScalarRows.H153
import ScalarRows.H154
import ScalarRows.H155

open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28ScalarFactorization.Intervals

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete scalar relation interval [148640,148740). -/
theorem I150 (i : Fin 149155) (hlo : 148640 ≤ i.val) (hhi : i.val < 148740) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 148690
  case pos =>
    by_cases h : i.val < 148665
    case pos =>
      by_cases h : i.val < 148652
      case pos =>
        by_cases h : i.val < 148646
        case pos =>
          by_cases h : i.val < 148643
          case pos =>
            by_cases h : i.val < 148641
            case pos =>
              have hir : i = Elkies28.K28ScalarIndex.rowFin 148640 := by
                apply Fin.ext
                simp only [Elkies28.K28ScalarIndex.rowFin_val]
                omega
              rw [hir]
              exact Elkies28.ScalarShards.G150.Row148640.done
            case neg =>
              by_cases h : i.val < 148642
              case pos =>
                have hir : i = Elkies28.K28ScalarIndex.rowFin 148641 := by
                  apply Fin.ext
                  simp only [Elkies28.K28ScalarIndex.rowFin_val]
                  omega
                rw [hir]
                exact Elkies28.ScalarShards.G150.Row148641.done
              case neg =>
                have hir : i = Elkies28.K28ScalarIndex.rowFin 148642 := by
                  apply Fin.ext
                  simp only [Elkies28.K28ScalarIndex.rowFin_val]
                  omega
                rw [hir]
                exact Elkies28.ScalarShards.G150.Row148642.done
          case neg =>
            by_cases h : i.val < 148644
            case pos =>
              have hir : i = Elkies28.K28ScalarIndex.rowFin 148643 := by
                apply Fin.ext
                simp only [Elkies28.K28ScalarIndex.rowFin_val]
                omega
              rw [hir]
              exact Elkies28.ScalarShards.G150.Row148643.done
            case neg =>
              by_cases h : i.val < 148645
              case pos =>
                have hir : i = Elkies28.K28ScalarIndex.rowFin 148644 := by
                  apply Fin.ext
                  simp only [Elkies28.K28ScalarIndex.rowFin_val]
                  omega
                rw [hir]
                exact Elkies28.ScalarShards.G150.Row148644.done
              case neg =>
                have hir : i = Elkies28.K28ScalarIndex.rowFin 148645 := by
                  apply Fin.ext
                  simp only [Elkies28.K28ScalarIndex.rowFin_val]
                  omega
                rw [hir]
                exact Elkies28.ScalarShards.G150.Row148645.done
        case neg =>
          by_cases h : i.val < 148649
          case pos =>
            by_cases h : i.val < 148647
            case pos =>
              have hir : i = (148646 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148646
            case neg =>
              by_cases h : i.val < 148648
              case pos =>
                have hir : i = (148647 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148647
              case neg =>
                have hir : i = (148648 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148648
          case neg =>
            by_cases h : i.val < 148650
            case pos =>
              have hir : i = (148649 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148649
            case neg =>
              by_cases h : i.val < 148651
              case pos =>
                have hir : i = (148650 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148650
              case neg =>
                have hir : i = (148651 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148651
      case neg =>
        by_cases h : i.val < 148658
        case pos =>
          by_cases h : i.val < 148655
          case pos =>
            by_cases h : i.val < 148653
            case pos =>
              have hir : i = (148652 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148652
            case neg =>
              by_cases h : i.val < 148654
              case pos =>
                have hir : i = (148653 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148653
              case neg =>
                have hir : i = (148654 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148654
          case neg =>
            by_cases h : i.val < 148656
            case pos =>
              have hir : i = (148655 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148655
            case neg =>
              by_cases h : i.val < 148657
              case pos =>
                have hir : i = (148656 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148656
              case neg =>
                have hir : i = (148657 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148657
        case neg =>
          by_cases h : i.val < 148661
          case pos =>
            by_cases h : i.val < 148659
            case pos =>
              have hir : i = (148658 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148658
            case neg =>
              by_cases h : i.val < 148660
              case pos =>
                have hir : i = (148659 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148659
              case neg =>
                have hir : i = (148660 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148660
          case neg =>
            by_cases h : i.val < 148663
            case pos =>
              by_cases h : i.val < 148662
              case pos =>
                have hir : i = (148661 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148661
              case neg =>
                have hir : i = (148662 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148662
            case neg =>
              by_cases h : i.val < 148664
              case pos =>
                have hir : i = (148663 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148663
              case neg =>
                have hir : i = (148664 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148664
    case neg =>
      by_cases h : i.val < 148677
      case pos =>
        by_cases h : i.val < 148671
        case pos =>
          by_cases h : i.val < 148668
          case pos =>
            by_cases h : i.val < 148666
            case pos =>
              have hir : i = (148665 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148665
            case neg =>
              by_cases h : i.val < 148667
              case pos =>
                have hir : i = (148666 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148666
              case neg =>
                have hir : i = (148667 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148667
          case neg =>
            by_cases h : i.val < 148669
            case pos =>
              have hir : i = (148668 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148668
            case neg =>
              by_cases h : i.val < 148670
              case pos =>
                have hir : i = (148669 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148669
              case neg =>
                have hir : i = (148670 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148670
        case neg =>
          by_cases h : i.val < 148674
          case pos =>
            by_cases h : i.val < 148672
            case pos =>
              have hir : i = (148671 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148671
            case neg =>
              by_cases h : i.val < 148673
              case pos =>
                have hir : i = (148672 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148672
              case neg =>
                have hir : i = (148673 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148673
          case neg =>
            by_cases h : i.val < 148675
            case pos =>
              have hir : i = (148674 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148674
            case neg =>
              by_cases h : i.val < 148676
              case pos =>
                have hir : i = (148675 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148675
              case neg =>
                have hir : i = (148676 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148676
      case neg =>
        by_cases h : i.val < 148683
        case pos =>
          by_cases h : i.val < 148680
          case pos =>
            by_cases h : i.val < 148678
            case pos =>
              have hir : i = (148677 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148677
            case neg =>
              by_cases h : i.val < 148679
              case pos =>
                have hir : i = (148678 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148678
              case neg =>
                have hir : i = (148679 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148679
          case neg =>
            by_cases h : i.val < 148681
            case pos =>
              have hir : i = (148680 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148680
            case neg =>
              by_cases h : i.val < 148682
              case pos =>
                have hir : i = (148681 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148681
              case neg =>
                have hir : i = (148682 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148682
        case neg =>
          by_cases h : i.val < 148686
          case pos =>
            by_cases h : i.val < 148684
            case pos =>
              have hir : i = (148683 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148683
            case neg =>
              by_cases h : i.val < 148685
              case pos =>
                have hir : i = (148684 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148684
              case neg =>
                have hir : i = (148685 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148685
          case neg =>
            by_cases h : i.val < 148688
            case pos =>
              by_cases h : i.val < 148687
              case pos =>
                have hir : i = (148686 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148686
              case neg =>
                have hir : i = (148687 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148687
            case neg =>
              by_cases h : i.val < 148689
              case pos =>
                have hir : i = (148688 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148688
              case neg =>
                have hir : i = (148689 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148689
  case neg =>
    by_cases h : i.val < 148715
    case pos =>
      by_cases h : i.val < 148702
      case pos =>
        by_cases h : i.val < 148696
        case pos =>
          by_cases h : i.val < 148693
          case pos =>
            by_cases h : i.val < 148691
            case pos =>
              have hir : i = (148690 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148690
            case neg =>
              by_cases h : i.val < 148692
              case pos =>
                have hir : i = (148691 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148691
              case neg =>
                have hir : i = (148692 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148692
          case neg =>
            by_cases h : i.val < 148694
            case pos =>
              have hir : i = (148693 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148693
            case neg =>
              by_cases h : i.val < 148695
              case pos =>
                have hir : i = (148694 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148694
              case neg =>
                have hir : i = (148695 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148695
        case neg =>
          by_cases h : i.val < 148699
          case pos =>
            by_cases h : i.val < 148697
            case pos =>
              have hir : i = (148696 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148696
            case neg =>
              by_cases h : i.val < 148698
              case pos =>
                have hir : i = (148697 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148697
              case neg =>
                have hir : i = (148698 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148698
          case neg =>
            by_cases h : i.val < 148700
            case pos =>
              have hir : i = (148699 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148699
            case neg =>
              by_cases h : i.val < 148701
              case pos =>
                have hir : i = (148700 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148700
              case neg =>
                have hir : i = (148701 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148701
      case neg =>
        by_cases h : i.val < 148708
        case pos =>
          by_cases h : i.val < 148705
          case pos =>
            by_cases h : i.val < 148703
            case pos =>
              have hir : i = (148702 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148702
            case neg =>
              by_cases h : i.val < 148704
              case pos =>
                have hir : i = (148703 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148703
              case neg =>
                have hir : i = (148704 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148704
          case neg =>
            by_cases h : i.val < 148706
            case pos =>
              have hir : i = (148705 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148705
            case neg =>
              by_cases h : i.val < 148707
              case pos =>
                have hir : i = (148706 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148706
              case neg =>
                have hir : i = (148707 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148707
        case neg =>
          by_cases h : i.val < 148711
          case pos =>
            by_cases h : i.val < 148709
            case pos =>
              have hir : i = (148708 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148708
            case neg =>
              by_cases h : i.val < 148710
              case pos =>
                have hir : i = (148709 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148709
              case neg =>
                have hir : i = (148710 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148710
          case neg =>
            by_cases h : i.val < 148713
            case pos =>
              by_cases h : i.val < 148712
              case pos =>
                have hir : i = (148711 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148711
              case neg =>
                have hir : i = (148712 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148712
            case neg =>
              by_cases h : i.val < 148714
              case pos =>
                have hir : i = (148713 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148713
              case neg =>
                have hir : i = (148714 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148714
    case neg =>
      by_cases h : i.val < 148727
      case pos =>
        by_cases h : i.val < 148721
        case pos =>
          by_cases h : i.val < 148718
          case pos =>
            by_cases h : i.val < 148716
            case pos =>
              have hir : i = (148715 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148715
            case neg =>
              by_cases h : i.val < 148717
              case pos =>
                have hir : i = (148716 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148716
              case neg =>
                have hir : i = (148717 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148717
          case neg =>
            by_cases h : i.val < 148719
            case pos =>
              have hir : i = (148718 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148718
            case neg =>
              by_cases h : i.val < 148720
              case pos =>
                have hir : i = (148719 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148719
              case neg =>
                have hir : i = (148720 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148720
        case neg =>
          by_cases h : i.val < 148724
          case pos =>
            by_cases h : i.val < 148722
            case pos =>
              have hir : i = (148721 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148721
            case neg =>
              by_cases h : i.val < 148723
              case pos =>
                have hir : i = (148722 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148722
              case neg =>
                have hir : i = (148723 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148723
          case neg =>
            by_cases h : i.val < 148725
            case pos =>
              have hir : i = (148724 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148724
            case neg =>
              by_cases h : i.val < 148726
              case pos =>
                have hir : i = (148725 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148725
              case neg =>
                have hir : i = (148726 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148726
      case neg =>
        by_cases h : i.val < 148733
        case pos =>
          by_cases h : i.val < 148730
          case pos =>
            by_cases h : i.val < 148728
            case pos =>
              have hir : i = (148727 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148727
            case neg =>
              by_cases h : i.val < 148729
              case pos =>
                have hir : i = (148728 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148728
              case neg =>
                have hir : i = (148729 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148729
          case neg =>
            by_cases h : i.val < 148731
            case pos =>
              have hir : i = (148730 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148730
            case neg =>
              by_cases h : i.val < 148732
              case pos =>
                have hir : i = (148731 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148731
              case neg =>
                have hir : i = (148732 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148732
        case neg =>
          by_cases h : i.val < 148736
          case pos =>
            by_cases h : i.val < 148734
            case pos =>
              have hir : i = (148733 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148733
            case neg =>
              by_cases h : i.val < 148735
              case pos =>
                have hir : i = (148734 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148734
              case neg =>
                have hir : i = (148735 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148735
          case neg =>
            by_cases h : i.val < 148738
            case pos =>
              by_cases h : i.val < 148737
              case pos =>
                have hir : i = (148736 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148736
              case neg =>
                have hir : i = (148737 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148737
            case neg =>
              by_cases h : i.val < 148739
              case pos =>
                have hir : i = (148738 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148738
              case neg =>
                have hir : i = (148739 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148739

#print axioms Elkies28.K28ScalarFactorization.Intervals.I150

/-- The complete scalar relation interval [148740,148840). -/
theorem I151 (i : Fin 149155) (hlo : 148740 ≤ i.val) (hhi : i.val < 148840) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 148790
  case pos =>
    by_cases h : i.val < 148765
    case pos =>
      by_cases h : i.val < 148752
      case pos =>
        by_cases h : i.val < 148746
        case pos =>
          by_cases h : i.val < 148743
          case pos =>
            by_cases h : i.val < 148741
            case pos =>
              have hir : i = (148740 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148740
            case neg =>
              by_cases h : i.val < 148742
              case pos =>
                have hir : i = (148741 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148741
              case neg =>
                have hir : i = (148742 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148742
          case neg =>
            by_cases h : i.val < 148744
            case pos =>
              have hir : i = (148743 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148743
            case neg =>
              by_cases h : i.val < 148745
              case pos =>
                have hir : i = (148744 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148744
              case neg =>
                have hir : i = (148745 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148745
        case neg =>
          by_cases h : i.val < 148749
          case pos =>
            by_cases h : i.val < 148747
            case pos =>
              have hir : i = (148746 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148746
            case neg =>
              by_cases h : i.val < 148748
              case pos =>
                have hir : i = (148747 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148747
              case neg =>
                have hir : i = (148748 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148748
          case neg =>
            by_cases h : i.val < 148750
            case pos =>
              have hir : i = (148749 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148749
            case neg =>
              by_cases h : i.val < 148751
              case pos =>
                have hir : i = (148750 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148750
              case neg =>
                have hir : i = (148751 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148751
      case neg =>
        by_cases h : i.val < 148758
        case pos =>
          by_cases h : i.val < 148755
          case pos =>
            by_cases h : i.val < 148753
            case pos =>
              have hir : i = (148752 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148752
            case neg =>
              by_cases h : i.val < 148754
              case pos =>
                have hir : i = (148753 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148753
              case neg =>
                have hir : i = (148754 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148754
          case neg =>
            by_cases h : i.val < 148756
            case pos =>
              have hir : i = (148755 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148755
            case neg =>
              by_cases h : i.val < 148757
              case pos =>
                have hir : i = (148756 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148756
              case neg =>
                have hir : i = (148757 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148757
        case neg =>
          by_cases h : i.val < 148761
          case pos =>
            by_cases h : i.val < 148759
            case pos =>
              have hir : i = (148758 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148758
            case neg =>
              by_cases h : i.val < 148760
              case pos =>
                have hir : i = (148759 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148759
              case neg =>
                have hir : i = (148760 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148760
          case neg =>
            by_cases h : i.val < 148763
            case pos =>
              by_cases h : i.val < 148762
              case pos =>
                have hir : i = (148761 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148761
              case neg =>
                have hir : i = (148762 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148762
            case neg =>
              by_cases h : i.val < 148764
              case pos =>
                have hir : i = (148763 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148763
              case neg =>
                have hir : i = (148764 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148764
    case neg =>
      by_cases h : i.val < 148777
      case pos =>
        by_cases h : i.val < 148771
        case pos =>
          by_cases h : i.val < 148768
          case pos =>
            by_cases h : i.val < 148766
            case pos =>
              have hir : i = (148765 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148765
            case neg =>
              by_cases h : i.val < 148767
              case pos =>
                have hir : i = (148766 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148766
              case neg =>
                have hir : i = (148767 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148767
          case neg =>
            by_cases h : i.val < 148769
            case pos =>
              have hir : i = (148768 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148768
            case neg =>
              by_cases h : i.val < 148770
              case pos =>
                have hir : i = (148769 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148769
              case neg =>
                have hir : i = (148770 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148770
        case neg =>
          by_cases h : i.val < 148774
          case pos =>
            by_cases h : i.val < 148772
            case pos =>
              have hir : i = (148771 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148771
            case neg =>
              by_cases h : i.val < 148773
              case pos =>
                have hir : i = (148772 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148772
              case neg =>
                have hir : i = (148773 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148773
          case neg =>
            by_cases h : i.val < 148775
            case pos =>
              have hir : i = (148774 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148774
            case neg =>
              by_cases h : i.val < 148776
              case pos =>
                have hir : i = (148775 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148775
              case neg =>
                have hir : i = (148776 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148776
      case neg =>
        by_cases h : i.val < 148783
        case pos =>
          by_cases h : i.val < 148780
          case pos =>
            by_cases h : i.val < 148778
            case pos =>
              have hir : i = (148777 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148777
            case neg =>
              by_cases h : i.val < 148779
              case pos =>
                have hir : i = (148778 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148778
              case neg =>
                have hir : i = (148779 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148779
          case neg =>
            by_cases h : i.val < 148781
            case pos =>
              have hir : i = (148780 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148780
            case neg =>
              by_cases h : i.val < 148782
              case pos =>
                have hir : i = (148781 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148781
              case neg =>
                have hir : i = (148782 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148782
        case neg =>
          by_cases h : i.val < 148786
          case pos =>
            by_cases h : i.val < 148784
            case pos =>
              have hir : i = (148783 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148783
            case neg =>
              by_cases h : i.val < 148785
              case pos =>
                have hir : i = (148784 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148784
              case neg =>
                have hir : i = (148785 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148785
          case neg =>
            by_cases h : i.val < 148788
            case pos =>
              by_cases h : i.val < 148787
              case pos =>
                have hir : i = (148786 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148786
              case neg =>
                have hir : i = (148787 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148787
            case neg =>
              by_cases h : i.val < 148789
              case pos =>
                have hir : i = (148788 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148788
              case neg =>
                have hir : i = (148789 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148789
  case neg =>
    by_cases h : i.val < 148815
    case pos =>
      by_cases h : i.val < 148802
      case pos =>
        by_cases h : i.val < 148796
        case pos =>
          by_cases h : i.val < 148793
          case pos =>
            by_cases h : i.val < 148791
            case pos =>
              have hir : i = (148790 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148790
            case neg =>
              by_cases h : i.val < 148792
              case pos =>
                have hir : i = (148791 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148791
              case neg =>
                have hir : i = (148792 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148792
          case neg =>
            by_cases h : i.val < 148794
            case pos =>
              have hir : i = (148793 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148793
            case neg =>
              by_cases h : i.val < 148795
              case pos =>
                have hir : i = (148794 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148794
              case neg =>
                have hir : i = (148795 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148795
        case neg =>
          by_cases h : i.val < 148799
          case pos =>
            by_cases h : i.val < 148797
            case pos =>
              have hir : i = (148796 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148796
            case neg =>
              by_cases h : i.val < 148798
              case pos =>
                have hir : i = (148797 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148797
              case neg =>
                have hir : i = (148798 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148798
          case neg =>
            by_cases h : i.val < 148800
            case pos =>
              have hir : i = (148799 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148799
            case neg =>
              by_cases h : i.val < 148801
              case pos =>
                have hir : i = (148800 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148800
              case neg =>
                have hir : i = (148801 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148801
      case neg =>
        by_cases h : i.val < 148808
        case pos =>
          by_cases h : i.val < 148805
          case pos =>
            by_cases h : i.val < 148803
            case pos =>
              have hir : i = (148802 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148802
            case neg =>
              by_cases h : i.val < 148804
              case pos =>
                have hir : i = (148803 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148803
              case neg =>
                have hir : i = (148804 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148804
          case neg =>
            by_cases h : i.val < 148806
            case pos =>
              have hir : i = (148805 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148805
            case neg =>
              by_cases h : i.val < 148807
              case pos =>
                have hir : i = (148806 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148806
              case neg =>
                have hir : i = (148807 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148807
        case neg =>
          by_cases h : i.val < 148811
          case pos =>
            by_cases h : i.val < 148809
            case pos =>
              have hir : i = (148808 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148808
            case neg =>
              by_cases h : i.val < 148810
              case pos =>
                have hir : i = (148809 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148809
              case neg =>
                have hir : i = (148810 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148810
          case neg =>
            by_cases h : i.val < 148813
            case pos =>
              by_cases h : i.val < 148812
              case pos =>
                have hir : i = (148811 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148811
              case neg =>
                have hir : i = (148812 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148812
            case neg =>
              by_cases h : i.val < 148814
              case pos =>
                have hir : i = (148813 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148813
              case neg =>
                have hir : i = (148814 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148814
    case neg =>
      by_cases h : i.val < 148827
      case pos =>
        by_cases h : i.val < 148821
        case pos =>
          by_cases h : i.val < 148818
          case pos =>
            by_cases h : i.val < 148816
            case pos =>
              have hir : i = (148815 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148815
            case neg =>
              by_cases h : i.val < 148817
              case pos =>
                have hir : i = (148816 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148816
              case neg =>
                have hir : i = (148817 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148817
          case neg =>
            by_cases h : i.val < 148819
            case pos =>
              have hir : i = (148818 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148818
            case neg =>
              by_cases h : i.val < 148820
              case pos =>
                have hir : i = (148819 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148819
              case neg =>
                have hir : i = (148820 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148820
        case neg =>
          by_cases h : i.val < 148824
          case pos =>
            by_cases h : i.val < 148822
            case pos =>
              have hir : i = (148821 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148821
            case neg =>
              by_cases h : i.val < 148823
              case pos =>
                have hir : i = (148822 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148822
              case neg =>
                have hir : i = (148823 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148823
          case neg =>
            by_cases h : i.val < 148825
            case pos =>
              have hir : i = (148824 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148824
            case neg =>
              by_cases h : i.val < 148826
              case pos =>
                have hir : i = (148825 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148825
              case neg =>
                have hir : i = (148826 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148826
      case neg =>
        by_cases h : i.val < 148833
        case pos =>
          by_cases h : i.val < 148830
          case pos =>
            by_cases h : i.val < 148828
            case pos =>
              have hir : i = (148827 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148827
            case neg =>
              by_cases h : i.val < 148829
              case pos =>
                have hir : i = (148828 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148828
              case neg =>
                have hir : i = (148829 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148829
          case neg =>
            by_cases h : i.val < 148831
            case pos =>
              have hir : i = (148830 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148830
            case neg =>
              by_cases h : i.val < 148832
              case pos =>
                have hir : i = (148831 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148831
              case neg =>
                have hir : i = (148832 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148832
        case neg =>
          by_cases h : i.val < 148836
          case pos =>
            by_cases h : i.val < 148834
            case pos =>
              have hir : i = (148833 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148833
            case neg =>
              by_cases h : i.val < 148835
              case pos =>
                have hir : i = (148834 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148834
              case neg =>
                have hir : i = (148835 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148835
          case neg =>
            by_cases h : i.val < 148838
            case pos =>
              by_cases h : i.val < 148837
              case pos =>
                have hir : i = (148836 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148836
              case neg =>
                have hir : i = (148837 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148837
            case neg =>
              by_cases h : i.val < 148839
              case pos =>
                have hir : i = (148838 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148838
              case neg =>
                have hir : i = (148839 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148839

#print axioms Elkies28.K28ScalarFactorization.Intervals.I151

/-- The complete scalar relation interval [148840,148940). -/
theorem I152 (i : Fin 149155) (hlo : 148840 ≤ i.val) (hhi : i.val < 148940) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 148890
  case pos =>
    by_cases h : i.val < 148865
    case pos =>
      by_cases h : i.val < 148852
      case pos =>
        by_cases h : i.val < 148846
        case pos =>
          by_cases h : i.val < 148843
          case pos =>
            by_cases h : i.val < 148841
            case pos =>
              have hir : i = (148840 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148840
            case neg =>
              by_cases h : i.val < 148842
              case pos =>
                have hir : i = (148841 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148841
              case neg =>
                have hir : i = (148842 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148842
          case neg =>
            by_cases h : i.val < 148844
            case pos =>
              have hir : i = (148843 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148843
            case neg =>
              by_cases h : i.val < 148845
              case pos =>
                have hir : i = (148844 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148844
              case neg =>
                have hir : i = (148845 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148845
        case neg =>
          by_cases h : i.val < 148849
          case pos =>
            by_cases h : i.val < 148847
            case pos =>
              have hir : i = (148846 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148846
            case neg =>
              by_cases h : i.val < 148848
              case pos =>
                have hir : i = (148847 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148847
              case neg =>
                have hir : i = (148848 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148848
          case neg =>
            by_cases h : i.val < 148850
            case pos =>
              have hir : i = (148849 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148849
            case neg =>
              by_cases h : i.val < 148851
              case pos =>
                have hir : i = (148850 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148850
              case neg =>
                have hir : i = (148851 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148851
      case neg =>
        by_cases h : i.val < 148858
        case pos =>
          by_cases h : i.val < 148855
          case pos =>
            by_cases h : i.val < 148853
            case pos =>
              have hir : i = (148852 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148852
            case neg =>
              by_cases h : i.val < 148854
              case pos =>
                have hir : i = (148853 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148853
              case neg =>
                have hir : i = (148854 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148854
          case neg =>
            by_cases h : i.val < 148856
            case pos =>
              have hir : i = (148855 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148855
            case neg =>
              by_cases h : i.val < 148857
              case pos =>
                have hir : i = (148856 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148856
              case neg =>
                have hir : i = (148857 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148857
        case neg =>
          by_cases h : i.val < 148861
          case pos =>
            by_cases h : i.val < 148859
            case pos =>
              have hir : i = (148858 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148858
            case neg =>
              by_cases h : i.val < 148860
              case pos =>
                have hir : i = (148859 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148859
              case neg =>
                have hir : i = (148860 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148860
          case neg =>
            by_cases h : i.val < 148863
            case pos =>
              by_cases h : i.val < 148862
              case pos =>
                have hir : i = (148861 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148861
              case neg =>
                have hir : i = (148862 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148862
            case neg =>
              by_cases h : i.val < 148864
              case pos =>
                have hir : i = (148863 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148863
              case neg =>
                have hir : i = (148864 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148864
    case neg =>
      by_cases h : i.val < 148877
      case pos =>
        by_cases h : i.val < 148871
        case pos =>
          by_cases h : i.val < 148868
          case pos =>
            by_cases h : i.val < 148866
            case pos =>
              have hir : i = (148865 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148865
            case neg =>
              by_cases h : i.val < 148867
              case pos =>
                have hir : i = (148866 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148866
              case neg =>
                have hir : i = (148867 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148867
          case neg =>
            by_cases h : i.val < 148869
            case pos =>
              have hir : i = (148868 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148868
            case neg =>
              by_cases h : i.val < 148870
              case pos =>
                have hir : i = (148869 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148869
              case neg =>
                have hir : i = (148870 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148870
        case neg =>
          by_cases h : i.val < 148874
          case pos =>
            by_cases h : i.val < 148872
            case pos =>
              have hir : i = (148871 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148871
            case neg =>
              by_cases h : i.val < 148873
              case pos =>
                have hir : i = (148872 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148872
              case neg =>
                have hir : i = (148873 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148873
          case neg =>
            by_cases h : i.val < 148875
            case pos =>
              have hir : i = (148874 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148874
            case neg =>
              by_cases h : i.val < 148876
              case pos =>
                have hir : i = (148875 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148875
              case neg =>
                have hir : i = (148876 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148876
      case neg =>
        by_cases h : i.val < 148883
        case pos =>
          by_cases h : i.val < 148880
          case pos =>
            by_cases h : i.val < 148878
            case pos =>
              have hir : i = (148877 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148877
            case neg =>
              by_cases h : i.val < 148879
              case pos =>
                have hir : i = (148878 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148878
              case neg =>
                have hir : i = (148879 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148879
          case neg =>
            by_cases h : i.val < 148881
            case pos =>
              have hir : i = (148880 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148880
            case neg =>
              by_cases h : i.val < 148882
              case pos =>
                have hir : i = (148881 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148881
              case neg =>
                have hir : i = (148882 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148882
        case neg =>
          by_cases h : i.val < 148886
          case pos =>
            by_cases h : i.val < 148884
            case pos =>
              have hir : i = (148883 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148883
            case neg =>
              by_cases h : i.val < 148885
              case pos =>
                have hir : i = (148884 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148884
              case neg =>
                have hir : i = (148885 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148885
          case neg =>
            by_cases h : i.val < 148888
            case pos =>
              by_cases h : i.val < 148887
              case pos =>
                have hir : i = (148886 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148886
              case neg =>
                have hir : i = (148887 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148887
            case neg =>
              by_cases h : i.val < 148889
              case pos =>
                have hir : i = (148888 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148888
              case neg =>
                have hir : i = (148889 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148889
  case neg =>
    by_cases h : i.val < 148915
    case pos =>
      by_cases h : i.val < 148902
      case pos =>
        by_cases h : i.val < 148896
        case pos =>
          by_cases h : i.val < 148893
          case pos =>
            by_cases h : i.val < 148891
            case pos =>
              have hir : i = (148890 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148890
            case neg =>
              by_cases h : i.val < 148892
              case pos =>
                have hir : i = (148891 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148891
              case neg =>
                have hir : i = (148892 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148892
          case neg =>
            by_cases h : i.val < 148894
            case pos =>
              have hir : i = (148893 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148893
            case neg =>
              by_cases h : i.val < 148895
              case pos =>
                have hir : i = (148894 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148894
              case neg =>
                have hir : i = (148895 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148895
        case neg =>
          by_cases h : i.val < 148899
          case pos =>
            by_cases h : i.val < 148897
            case pos =>
              have hir : i = (148896 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148896
            case neg =>
              by_cases h : i.val < 148898
              case pos =>
                have hir : i = (148897 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148897
              case neg =>
                have hir : i = (148898 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148898
          case neg =>
            by_cases h : i.val < 148900
            case pos =>
              have hir : i = (148899 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148899
            case neg =>
              by_cases h : i.val < 148901
              case pos =>
                have hir : i = (148900 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148900
              case neg =>
                have hir : i = (148901 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148901
      case neg =>
        by_cases h : i.val < 148908
        case pos =>
          by_cases h : i.val < 148905
          case pos =>
            by_cases h : i.val < 148903
            case pos =>
              have hir : i = (148902 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148902
            case neg =>
              by_cases h : i.val < 148904
              case pos =>
                have hir : i = (148903 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148903
              case neg =>
                have hir : i = (148904 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148904
          case neg =>
            by_cases h : i.val < 148906
            case pos =>
              have hir : i = (148905 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148905
            case neg =>
              by_cases h : i.val < 148907
              case pos =>
                have hir : i = (148906 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148906
              case neg =>
                have hir : i = (148907 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148907
        case neg =>
          by_cases h : i.val < 148911
          case pos =>
            by_cases h : i.val < 148909
            case pos =>
              have hir : i = (148908 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148908
            case neg =>
              by_cases h : i.val < 148910
              case pos =>
                have hir : i = (148909 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148909
              case neg =>
                have hir : i = (148910 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148910
          case neg =>
            by_cases h : i.val < 148913
            case pos =>
              by_cases h : i.val < 148912
              case pos =>
                have hir : i = (148911 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148911
              case neg =>
                have hir : i = (148912 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148912
            case neg =>
              by_cases h : i.val < 148914
              case pos =>
                have hir : i = (148913 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148913
              case neg =>
                have hir : i = (148914 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148914
    case neg =>
      by_cases h : i.val < 148927
      case pos =>
        by_cases h : i.val < 148921
        case pos =>
          by_cases h : i.val < 148918
          case pos =>
            by_cases h : i.val < 148916
            case pos =>
              have hir : i = (148915 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148915
            case neg =>
              by_cases h : i.val < 148917
              case pos =>
                have hir : i = (148916 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148916
              case neg =>
                have hir : i = (148917 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148917
          case neg =>
            by_cases h : i.val < 148919
            case pos =>
              have hir : i = (148918 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148918
            case neg =>
              by_cases h : i.val < 148920
              case pos =>
                have hir : i = (148919 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148919
              case neg =>
                have hir : i = (148920 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148920
        case neg =>
          by_cases h : i.val < 148924
          case pos =>
            by_cases h : i.val < 148922
            case pos =>
              have hir : i = (148921 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148921
            case neg =>
              by_cases h : i.val < 148923
              case pos =>
                have hir : i = (148922 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148922
              case neg =>
                have hir : i = (148923 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148923
          case neg =>
            by_cases h : i.val < 148925
            case pos =>
              have hir : i = (148924 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148924
            case neg =>
              by_cases h : i.val < 148926
              case pos =>
                have hir : i = (148925 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148925
              case neg =>
                have hir : i = (148926 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148926
      case neg =>
        by_cases h : i.val < 148933
        case pos =>
          by_cases h : i.val < 148930
          case pos =>
            by_cases h : i.val < 148928
            case pos =>
              have hir : i = (148927 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148927
            case neg =>
              by_cases h : i.val < 148929
              case pos =>
                have hir : i = (148928 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148928
              case neg =>
                have hir : i = (148929 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148929
          case neg =>
            by_cases h : i.val < 148931
            case pos =>
              have hir : i = (148930 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148930
            case neg =>
              by_cases h : i.val < 148932
              case pos =>
                have hir : i = (148931 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148931
              case neg =>
                have hir : i = (148932 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148932
        case neg =>
          by_cases h : i.val < 148936
          case pos =>
            by_cases h : i.val < 148934
            case pos =>
              have hir : i = (148933 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148933
            case neg =>
              by_cases h : i.val < 148935
              case pos =>
                have hir : i = (148934 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148934
              case neg =>
                have hir : i = (148935 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148935
          case neg =>
            by_cases h : i.val < 148938
            case pos =>
              by_cases h : i.val < 148937
              case pos =>
                have hir : i = (148936 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148936
              case neg =>
                have hir : i = (148937 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148937
            case neg =>
              by_cases h : i.val < 148939
              case pos =>
                have hir : i = (148938 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148938
              case neg =>
                have hir : i = (148939 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148939

#print axioms Elkies28.K28ScalarFactorization.Intervals.I152

/-- The complete scalar relation interval [148940,149040). -/
theorem I153 (i : Fin 149155) (hlo : 148940 ≤ i.val) (hhi : i.val < 149040) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 148990
  case pos =>
    by_cases h : i.val < 148965
    case pos =>
      by_cases h : i.val < 148952
      case pos =>
        by_cases h : i.val < 148946
        case pos =>
          by_cases h : i.val < 148943
          case pos =>
            by_cases h : i.val < 148941
            case pos =>
              have hir : i = (148940 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148940
            case neg =>
              by_cases h : i.val < 148942
              case pos =>
                have hir : i = (148941 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148941
              case neg =>
                have hir : i = (148942 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148942
          case neg =>
            by_cases h : i.val < 148944
            case pos =>
              have hir : i = (148943 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148943
            case neg =>
              by_cases h : i.val < 148945
              case pos =>
                have hir : i = (148944 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148944
              case neg =>
                have hir : i = (148945 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148945
        case neg =>
          by_cases h : i.val < 148949
          case pos =>
            by_cases h : i.val < 148947
            case pos =>
              have hir : i = (148946 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148946
            case neg =>
              by_cases h : i.val < 148948
              case pos =>
                have hir : i = (148947 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148947
              case neg =>
                have hir : i = (148948 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148948
          case neg =>
            by_cases h : i.val < 148950
            case pos =>
              have hir : i = (148949 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148949
            case neg =>
              by_cases h : i.val < 148951
              case pos =>
                have hir : i = (148950 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148950
              case neg =>
                have hir : i = (148951 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148951
      case neg =>
        by_cases h : i.val < 148958
        case pos =>
          by_cases h : i.val < 148955
          case pos =>
            by_cases h : i.val < 148953
            case pos =>
              have hir : i = (148952 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148952
            case neg =>
              by_cases h : i.val < 148954
              case pos =>
                have hir : i = (148953 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148953
              case neg =>
                have hir : i = (148954 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148954
          case neg =>
            by_cases h : i.val < 148956
            case pos =>
              have hir : i = (148955 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148955
            case neg =>
              by_cases h : i.val < 148957
              case pos =>
                have hir : i = (148956 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148956
              case neg =>
                have hir : i = (148957 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148957
        case neg =>
          by_cases h : i.val < 148961
          case pos =>
            by_cases h : i.val < 148959
            case pos =>
              have hir : i = (148958 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148958
            case neg =>
              by_cases h : i.val < 148960
              case pos =>
                have hir : i = (148959 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148959
              case neg =>
                have hir : i = (148960 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148960
          case neg =>
            by_cases h : i.val < 148963
            case pos =>
              by_cases h : i.val < 148962
              case pos =>
                have hir : i = (148961 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148961
              case neg =>
                have hir : i = (148962 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148962
            case neg =>
              by_cases h : i.val < 148964
              case pos =>
                have hir : i = (148963 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148963
              case neg =>
                have hir : i = (148964 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148964
    case neg =>
      by_cases h : i.val < 148977
      case pos =>
        by_cases h : i.val < 148971
        case pos =>
          by_cases h : i.val < 148968
          case pos =>
            by_cases h : i.val < 148966
            case pos =>
              have hir : i = (148965 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148965
            case neg =>
              by_cases h : i.val < 148967
              case pos =>
                have hir : i = (148966 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148966
              case neg =>
                have hir : i = (148967 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148967
          case neg =>
            by_cases h : i.val < 148969
            case pos =>
              have hir : i = (148968 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148968
            case neg =>
              by_cases h : i.val < 148970
              case pos =>
                have hir : i = (148969 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148969
              case neg =>
                have hir : i = (148970 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148970
        case neg =>
          by_cases h : i.val < 148974
          case pos =>
            by_cases h : i.val < 148972
            case pos =>
              have hir : i = (148971 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148971
            case neg =>
              by_cases h : i.val < 148973
              case pos =>
                have hir : i = (148972 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148972
              case neg =>
                have hir : i = (148973 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148973
          case neg =>
            by_cases h : i.val < 148975
            case pos =>
              have hir : i = (148974 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148974
            case neg =>
              by_cases h : i.val < 148976
              case pos =>
                have hir : i = (148975 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148975
              case neg =>
                have hir : i = (148976 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148976
      case neg =>
        by_cases h : i.val < 148983
        case pos =>
          by_cases h : i.val < 148980
          case pos =>
            by_cases h : i.val < 148978
            case pos =>
              have hir : i = (148977 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148977
            case neg =>
              by_cases h : i.val < 148979
              case pos =>
                have hir : i = (148978 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148978
              case neg =>
                have hir : i = (148979 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148979
          case neg =>
            by_cases h : i.val < 148981
            case pos =>
              have hir : i = (148980 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148980
            case neg =>
              by_cases h : i.val < 148982
              case pos =>
                have hir : i = (148981 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148981
              case neg =>
                have hir : i = (148982 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148982
        case neg =>
          by_cases h : i.val < 148986
          case pos =>
            by_cases h : i.val < 148984
            case pos =>
              have hir : i = (148983 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148983
            case neg =>
              by_cases h : i.val < 148985
              case pos =>
                have hir : i = (148984 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148984
              case neg =>
                have hir : i = (148985 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148985
          case neg =>
            by_cases h : i.val < 148988
            case pos =>
              by_cases h : i.val < 148987
              case pos =>
                have hir : i = (148986 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148986
              case neg =>
                have hir : i = (148987 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148987
            case neg =>
              by_cases h : i.val < 148989
              case pos =>
                have hir : i = (148988 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148988
              case neg =>
                have hir : i = (148989 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148989
  case neg =>
    by_cases h : i.val < 149015
    case pos =>
      by_cases h : i.val < 149002
      case pos =>
        by_cases h : i.val < 148996
        case pos =>
          by_cases h : i.val < 148993
          case pos =>
            by_cases h : i.val < 148991
            case pos =>
              have hir : i = (148990 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148990
            case neg =>
              by_cases h : i.val < 148992
              case pos =>
                have hir : i = (148991 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148991
              case neg =>
                have hir : i = (148992 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148992
          case neg =>
            by_cases h : i.val < 148994
            case pos =>
              have hir : i = (148993 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148993
            case neg =>
              by_cases h : i.val < 148995
              case pos =>
                have hir : i = (148994 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148994
              case neg =>
                have hir : i = (148995 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148995
        case neg =>
          by_cases h : i.val < 148999
          case pos =>
            by_cases h : i.val < 148997
            case pos =>
              have hir : i = (148996 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148996
            case neg =>
              by_cases h : i.val < 148998
              case pos =>
                have hir : i = (148997 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148997
              case neg =>
                have hir : i = (148998 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_148998
          case neg =>
            by_cases h : i.val < 149000
            case pos =>
              have hir : i = (148999 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_148999
            case neg =>
              by_cases h : i.val < 149001
              case pos =>
                have hir : i = (149000 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149000
              case neg =>
                have hir : i = (149001 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149001
      case neg =>
        by_cases h : i.val < 149008
        case pos =>
          by_cases h : i.val < 149005
          case pos =>
            by_cases h : i.val < 149003
            case pos =>
              have hir : i = (149002 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149002
            case neg =>
              by_cases h : i.val < 149004
              case pos =>
                have hir : i = (149003 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149003
              case neg =>
                have hir : i = (149004 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149004
          case neg =>
            by_cases h : i.val < 149006
            case pos =>
              have hir : i = (149005 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149005
            case neg =>
              by_cases h : i.val < 149007
              case pos =>
                have hir : i = (149006 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149006
              case neg =>
                have hir : i = (149007 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149007
        case neg =>
          by_cases h : i.val < 149011
          case pos =>
            by_cases h : i.val < 149009
            case pos =>
              have hir : i = (149008 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149008
            case neg =>
              by_cases h : i.val < 149010
              case pos =>
                have hir : i = (149009 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149009
              case neg =>
                have hir : i = (149010 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149010
          case neg =>
            by_cases h : i.val < 149013
            case pos =>
              by_cases h : i.val < 149012
              case pos =>
                have hir : i = (149011 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149011
              case neg =>
                have hir : i = (149012 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149012
            case neg =>
              by_cases h : i.val < 149014
              case pos =>
                have hir : i = (149013 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149013
              case neg =>
                have hir : i = (149014 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149014
    case neg =>
      by_cases h : i.val < 149027
      case pos =>
        by_cases h : i.val < 149021
        case pos =>
          by_cases h : i.val < 149018
          case pos =>
            by_cases h : i.val < 149016
            case pos =>
              have hir : i = (149015 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149015
            case neg =>
              by_cases h : i.val < 149017
              case pos =>
                have hir : i = (149016 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149016
              case neg =>
                have hir : i = (149017 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149017
          case neg =>
            by_cases h : i.val < 149019
            case pos =>
              have hir : i = (149018 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149018
            case neg =>
              by_cases h : i.val < 149020
              case pos =>
                have hir : i = (149019 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149019
              case neg =>
                have hir : i = (149020 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149020
        case neg =>
          by_cases h : i.val < 149024
          case pos =>
            by_cases h : i.val < 149022
            case pos =>
              have hir : i = (149021 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149021
            case neg =>
              by_cases h : i.val < 149023
              case pos =>
                have hir : i = (149022 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149022
              case neg =>
                have hir : i = (149023 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149023
          case neg =>
            by_cases h : i.val < 149025
            case pos =>
              have hir : i = (149024 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149024
            case neg =>
              by_cases h : i.val < 149026
              case pos =>
                have hir : i = (149025 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149025
              case neg =>
                have hir : i = (149026 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149026
      case neg =>
        by_cases h : i.val < 149033
        case pos =>
          by_cases h : i.val < 149030
          case pos =>
            by_cases h : i.val < 149028
            case pos =>
              have hir : i = (149027 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149027
            case neg =>
              by_cases h : i.val < 149029
              case pos =>
                have hir : i = (149028 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149028
              case neg =>
                have hir : i = (149029 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149029
          case neg =>
            by_cases h : i.val < 149031
            case pos =>
              have hir : i = (149030 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149030
            case neg =>
              by_cases h : i.val < 149032
              case pos =>
                have hir : i = (149031 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149031
              case neg =>
                have hir : i = (149032 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149032
        case neg =>
          by_cases h : i.val < 149036
          case pos =>
            by_cases h : i.val < 149034
            case pos =>
              have hir : i = (149033 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149033
            case neg =>
              by_cases h : i.val < 149035
              case pos =>
                have hir : i = (149034 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149034
              case neg =>
                have hir : i = (149035 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149035
          case neg =>
            by_cases h : i.val < 149038
            case pos =>
              by_cases h : i.val < 149037
              case pos =>
                have hir : i = (149036 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149036
              case neg =>
                have hir : i = (149037 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149037
            case neg =>
              by_cases h : i.val < 149039
              case pos =>
                have hir : i = (149038 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149038
              case neg =>
                have hir : i = (149039 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149039

#print axioms Elkies28.K28ScalarFactorization.Intervals.I153

/-- The complete scalar relation interval [149040,149140). -/
theorem I154 (i : Fin 149155) (hlo : 149040 ≤ i.val) (hhi : i.val < 149140) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 149090
  case pos =>
    by_cases h : i.val < 149065
    case pos =>
      by_cases h : i.val < 149052
      case pos =>
        by_cases h : i.val < 149046
        case pos =>
          by_cases h : i.val < 149043
          case pos =>
            by_cases h : i.val < 149041
            case pos =>
              have hir : i = (149040 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149040
            case neg =>
              by_cases h : i.val < 149042
              case pos =>
                have hir : i = (149041 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149041
              case neg =>
                have hir : i = (149042 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149042
          case neg =>
            by_cases h : i.val < 149044
            case pos =>
              have hir : i = (149043 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149043
            case neg =>
              by_cases h : i.val < 149045
              case pos =>
                have hir : i = (149044 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149044
              case neg =>
                have hir : i = (149045 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149045
        case neg =>
          by_cases h : i.val < 149049
          case pos =>
            by_cases h : i.val < 149047
            case pos =>
              have hir : i = (149046 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149046
            case neg =>
              by_cases h : i.val < 149048
              case pos =>
                have hir : i = (149047 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149047
              case neg =>
                have hir : i = (149048 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149048
          case neg =>
            by_cases h : i.val < 149050
            case pos =>
              have hir : i = (149049 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149049
            case neg =>
              by_cases h : i.val < 149051
              case pos =>
                have hir : i = (149050 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149050
              case neg =>
                have hir : i = (149051 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149051
      case neg =>
        by_cases h : i.val < 149058
        case pos =>
          by_cases h : i.val < 149055
          case pos =>
            by_cases h : i.val < 149053
            case pos =>
              have hir : i = (149052 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149052
            case neg =>
              by_cases h : i.val < 149054
              case pos =>
                have hir : i = (149053 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149053
              case neg =>
                have hir : i = (149054 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149054
          case neg =>
            by_cases h : i.val < 149056
            case pos =>
              have hir : i = (149055 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149055
            case neg =>
              by_cases h : i.val < 149057
              case pos =>
                have hir : i = (149056 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149056
              case neg =>
                have hir : i = (149057 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149057
        case neg =>
          by_cases h : i.val < 149061
          case pos =>
            by_cases h : i.val < 149059
            case pos =>
              have hir : i = (149058 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149058
            case neg =>
              by_cases h : i.val < 149060
              case pos =>
                have hir : i = (149059 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149059
              case neg =>
                have hir : i = (149060 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149060
          case neg =>
            by_cases h : i.val < 149063
            case pos =>
              by_cases h : i.val < 149062
              case pos =>
                have hir : i = (149061 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149061
              case neg =>
                have hir : i = (149062 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149062
            case neg =>
              by_cases h : i.val < 149064
              case pos =>
                have hir : i = (149063 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149063
              case neg =>
                have hir : i = (149064 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149064
    case neg =>
      by_cases h : i.val < 149077
      case pos =>
        by_cases h : i.val < 149071
        case pos =>
          by_cases h : i.val < 149068
          case pos =>
            by_cases h : i.val < 149066
            case pos =>
              have hir : i = (149065 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149065
            case neg =>
              by_cases h : i.val < 149067
              case pos =>
                have hir : i = (149066 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149066
              case neg =>
                have hir : i = (149067 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149067
          case neg =>
            by_cases h : i.val < 149069
            case pos =>
              have hir : i = (149068 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149068
            case neg =>
              by_cases h : i.val < 149070
              case pos =>
                have hir : i = (149069 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149069
              case neg =>
                have hir : i = (149070 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149070
        case neg =>
          by_cases h : i.val < 149074
          case pos =>
            by_cases h : i.val < 149072
            case pos =>
              have hir : i = (149071 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149071
            case neg =>
              by_cases h : i.val < 149073
              case pos =>
                have hir : i = (149072 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149072
              case neg =>
                have hir : i = (149073 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149073
          case neg =>
            by_cases h : i.val < 149075
            case pos =>
              have hir : i = (149074 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149074
            case neg =>
              by_cases h : i.val < 149076
              case pos =>
                have hir : i = (149075 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149075
              case neg =>
                have hir : i = (149076 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149076
      case neg =>
        by_cases h : i.val < 149083
        case pos =>
          by_cases h : i.val < 149080
          case pos =>
            by_cases h : i.val < 149078
            case pos =>
              have hir : i = (149077 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149077
            case neg =>
              by_cases h : i.val < 149079
              case pos =>
                have hir : i = (149078 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149078
              case neg =>
                have hir : i = (149079 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149079
          case neg =>
            by_cases h : i.val < 149081
            case pos =>
              have hir : i = (149080 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149080
            case neg =>
              by_cases h : i.val < 149082
              case pos =>
                have hir : i = (149081 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149081
              case neg =>
                have hir : i = (149082 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149082
        case neg =>
          by_cases h : i.val < 149086
          case pos =>
            by_cases h : i.val < 149084
            case pos =>
              have hir : i = (149083 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149083
            case neg =>
              by_cases h : i.val < 149085
              case pos =>
                have hir : i = (149084 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149084
              case neg =>
                have hir : i = (149085 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149085
          case neg =>
            by_cases h : i.val < 149088
            case pos =>
              by_cases h : i.val < 149087
              case pos =>
                have hir : i = (149086 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149086
              case neg =>
                have hir : i = (149087 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149087
            case neg =>
              by_cases h : i.val < 149089
              case pos =>
                have hir : i = (149088 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149088
              case neg =>
                have hir : i = (149089 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149089
  case neg =>
    by_cases h : i.val < 149115
    case pos =>
      by_cases h : i.val < 149102
      case pos =>
        by_cases h : i.val < 149096
        case pos =>
          by_cases h : i.val < 149093
          case pos =>
            by_cases h : i.val < 149091
            case pos =>
              have hir : i = (149090 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149090
            case neg =>
              by_cases h : i.val < 149092
              case pos =>
                have hir : i = (149091 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149091
              case neg =>
                have hir : i = (149092 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149092
          case neg =>
            by_cases h : i.val < 149094
            case pos =>
              have hir : i = (149093 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149093
            case neg =>
              by_cases h : i.val < 149095
              case pos =>
                have hir : i = (149094 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149094
              case neg =>
                have hir : i = (149095 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149095
        case neg =>
          by_cases h : i.val < 149099
          case pos =>
            by_cases h : i.val < 149097
            case pos =>
              have hir : i = (149096 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149096
            case neg =>
              by_cases h : i.val < 149098
              case pos =>
                have hir : i = (149097 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149097
              case neg =>
                have hir : i = (149098 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149098
          case neg =>
            by_cases h : i.val < 149100
            case pos =>
              have hir : i = (149099 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149099
            case neg =>
              by_cases h : i.val < 149101
              case pos =>
                have hir : i = (149100 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149100
              case neg =>
                have hir : i = (149101 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149101
      case neg =>
        by_cases h : i.val < 149108
        case pos =>
          by_cases h : i.val < 149105
          case pos =>
            by_cases h : i.val < 149103
            case pos =>
              have hir : i = (149102 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149102
            case neg =>
              by_cases h : i.val < 149104
              case pos =>
                have hir : i = (149103 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149103
              case neg =>
                have hir : i = (149104 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149104
          case neg =>
            by_cases h : i.val < 149106
            case pos =>
              have hir : i = (149105 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149105
            case neg =>
              by_cases h : i.val < 149107
              case pos =>
                have hir : i = (149106 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149106
              case neg =>
                have hir : i = (149107 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149107
        case neg =>
          by_cases h : i.val < 149111
          case pos =>
            by_cases h : i.val < 149109
            case pos =>
              have hir : i = (149108 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149108
            case neg =>
              by_cases h : i.val < 149110
              case pos =>
                have hir : i = (149109 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149109
              case neg =>
                have hir : i = (149110 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149110
          case neg =>
            by_cases h : i.val < 149113
            case pos =>
              by_cases h : i.val < 149112
              case pos =>
                have hir : i = (149111 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149111
              case neg =>
                have hir : i = (149112 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149112
            case neg =>
              by_cases h : i.val < 149114
              case pos =>
                have hir : i = (149113 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149113
              case neg =>
                have hir : i = (149114 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149114
    case neg =>
      by_cases h : i.val < 149127
      case pos =>
        by_cases h : i.val < 149121
        case pos =>
          by_cases h : i.val < 149118
          case pos =>
            by_cases h : i.val < 149116
            case pos =>
              have hir : i = (149115 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149115
            case neg =>
              by_cases h : i.val < 149117
              case pos =>
                have hir : i = (149116 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149116
              case neg =>
                have hir : i = (149117 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149117
          case neg =>
            by_cases h : i.val < 149119
            case pos =>
              have hir : i = (149118 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149118
            case neg =>
              by_cases h : i.val < 149120
              case pos =>
                have hir : i = (149119 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149119
              case neg =>
                have hir : i = (149120 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149120
        case neg =>
          by_cases h : i.val < 149124
          case pos =>
            by_cases h : i.val < 149122
            case pos =>
              have hir : i = (149121 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149121
            case neg =>
              by_cases h : i.val < 149123
              case pos =>
                have hir : i = (149122 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149122
              case neg =>
                have hir : i = (149123 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149123
          case neg =>
            by_cases h : i.val < 149125
            case pos =>
              have hir : i = (149124 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149124
            case neg =>
              by_cases h : i.val < 149126
              case pos =>
                have hir : i = (149125 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149125
              case neg =>
                have hir : i = (149126 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149126
      case neg =>
        by_cases h : i.val < 149133
        case pos =>
          by_cases h : i.val < 149130
          case pos =>
            by_cases h : i.val < 149128
            case pos =>
              have hir : i = (149127 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149127
            case neg =>
              by_cases h : i.val < 149129
              case pos =>
                have hir : i = (149128 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149128
              case neg =>
                have hir : i = (149129 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149129
          case neg =>
            by_cases h : i.val < 149131
            case pos =>
              have hir : i = (149130 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149130
            case neg =>
              by_cases h : i.val < 149132
              case pos =>
                have hir : i = (149131 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149131
              case neg =>
                have hir : i = (149132 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149132
        case neg =>
          by_cases h : i.val < 149136
          case pos =>
            by_cases h : i.val < 149134
            case pos =>
              have hir : i = (149133 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149133
            case neg =>
              by_cases h : i.val < 149135
              case pos =>
                have hir : i = (149134 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149134
              case neg =>
                have hir : i = (149135 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149135
          case neg =>
            by_cases h : i.val < 149138
            case pos =>
              by_cases h : i.val < 149137
              case pos =>
                have hir : i = (149136 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149136
              case neg =>
                have hir : i = (149137 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149137
            case neg =>
              by_cases h : i.val < 149139
              case pos =>
                have hir : i = (149138 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149138
              case neg =>
                have hir : i = (149139 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149139

#print axioms Elkies28.K28ScalarFactorization.Intervals.I154

/-- The complete scalar relation interval [149140,149240). -/
theorem I155 (i : Fin 149155) (hlo : 149140 ≤ i.val) (hhi : i.val < 149240) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases h : i.val < 149190
  case pos =>
    by_cases h : i.val < 149165
    case pos =>
      by_cases h : i.val < 149152
      case pos =>
        by_cases h : i.val < 149146
        case pos =>
          by_cases h : i.val < 149143
          case pos =>
            by_cases h : i.val < 149141
            case pos =>
              have hir : i = (149140 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149140
            case neg =>
              by_cases h : i.val < 149142
              case pos =>
                have hir : i = (149141 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149141
              case neg =>
                have hir : i = (149142 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149142
          case neg =>
            by_cases h : i.val < 149144
            case pos =>
              have hir : i = (149143 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149143
            case neg =>
              by_cases h : i.val < 149145
              case pos =>
                have hir : i = (149144 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149144
              case neg =>
                have hir : i = (149145 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149145
        case neg =>
          by_cases h : i.val < 149149
          case pos =>
            by_cases h : i.val < 149147
            case pos =>
              have hir : i = (149146 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149146
            case neg =>
              by_cases h : i.val < 149148
              case pos =>
                have hir : i = (149147 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149147
              case neg =>
                have hir : i = (149148 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149148
          case neg =>
            by_cases h : i.val < 149150
            case pos =>
              have hir : i = (149149 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149149
            case neg =>
              by_cases h : i.val < 149151
              case pos =>
                have hir : i = (149150 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149150
              case neg =>
                have hir : i = (149151 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149151
      case neg =>
        by_cases h : i.val < 149158
        case pos =>
          by_cases h : i.val < 149155
          case pos =>
            by_cases h : i.val < 149153
            case pos =>
              have hir : i = (149152 : Fin 149155) := by
                apply Fin.ext
                omega
              rw [hir]
              exact Elkies28.K28ScalarFactorization.Rows.row_149152
            case neg =>
              by_cases h : i.val < 149154
              case pos =>
                have hir : i = (149153 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149153
              case neg =>
                have hir : i = (149154 : Fin 149155) := by
                  apply Fin.ext
                  omega
                rw [hir]
                exact Elkies28.K28ScalarFactorization.Rows.row_149154
          case neg =>
            by_cases h : i.val < 149156
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149157
              case pos =>
                omega
              case neg =>
                omega
        case neg =>
          by_cases h : i.val < 149161
          case pos =>
            by_cases h : i.val < 149159
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149160
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149163
            case pos =>
              by_cases h : i.val < 149162
              case pos =>
                omega
              case neg =>
                omega
            case neg =>
              by_cases h : i.val < 149164
              case pos =>
                omega
              case neg =>
                omega
    case neg =>
      by_cases h : i.val < 149177
      case pos =>
        by_cases h : i.val < 149171
        case pos =>
          by_cases h : i.val < 149168
          case pos =>
            by_cases h : i.val < 149166
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149167
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149169
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149170
              case pos =>
                omega
              case neg =>
                omega
        case neg =>
          by_cases h : i.val < 149174
          case pos =>
            by_cases h : i.val < 149172
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149173
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149175
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149176
              case pos =>
                omega
              case neg =>
                omega
      case neg =>
        by_cases h : i.val < 149183
        case pos =>
          by_cases h : i.val < 149180
          case pos =>
            by_cases h : i.val < 149178
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149179
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149181
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149182
              case pos =>
                omega
              case neg =>
                omega
        case neg =>
          by_cases h : i.val < 149186
          case pos =>
            by_cases h : i.val < 149184
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149185
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149188
            case pos =>
              by_cases h : i.val < 149187
              case pos =>
                omega
              case neg =>
                omega
            case neg =>
              by_cases h : i.val < 149189
              case pos =>
                omega
              case neg =>
                omega
  case neg =>
    by_cases h : i.val < 149215
    case pos =>
      by_cases h : i.val < 149202
      case pos =>
        by_cases h : i.val < 149196
        case pos =>
          by_cases h : i.val < 149193
          case pos =>
            by_cases h : i.val < 149191
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149192
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149194
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149195
              case pos =>
                omega
              case neg =>
                omega
        case neg =>
          by_cases h : i.val < 149199
          case pos =>
            by_cases h : i.val < 149197
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149198
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149200
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149201
              case pos =>
                omega
              case neg =>
                omega
      case neg =>
        by_cases h : i.val < 149208
        case pos =>
          by_cases h : i.val < 149205
          case pos =>
            by_cases h : i.val < 149203
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149204
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149206
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149207
              case pos =>
                omega
              case neg =>
                omega
        case neg =>
          by_cases h : i.val < 149211
          case pos =>
            by_cases h : i.val < 149209
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149210
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149213
            case pos =>
              by_cases h : i.val < 149212
              case pos =>
                omega
              case neg =>
                omega
            case neg =>
              by_cases h : i.val < 149214
              case pos =>
                omega
              case neg =>
                omega
    case neg =>
      by_cases h : i.val < 149227
      case pos =>
        by_cases h : i.val < 149221
        case pos =>
          by_cases h : i.val < 149218
          case pos =>
            by_cases h : i.val < 149216
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149217
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149219
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149220
              case pos =>
                omega
              case neg =>
                omega
        case neg =>
          by_cases h : i.val < 149224
          case pos =>
            by_cases h : i.val < 149222
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149223
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149225
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149226
              case pos =>
                omega
              case neg =>
                omega
      case neg =>
        by_cases h : i.val < 149233
        case pos =>
          by_cases h : i.val < 149230
          case pos =>
            by_cases h : i.val < 149228
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149229
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149231
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149232
              case pos =>
                omega
              case neg =>
                omega
        case neg =>
          by_cases h : i.val < 149236
          case pos =>
            by_cases h : i.val < 149234
            case pos =>
              omega
            case neg =>
              by_cases h : i.val < 149235
              case pos =>
                omega
              case neg =>
                omega
          case neg =>
            by_cases h : i.val < 149238
            case pos =>
              by_cases h : i.val < 149237
              case pos =>
                omega
              case neg =>
                omega
            case neg =>
              by_cases h : i.val < 149239
              case pos =>
                omega
              case neg =>
                omega

#print axioms Elkies28.K28ScalarFactorization.Intervals.I155

end Elkies28.K28ScalarFactorization.Intervals
