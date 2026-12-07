import K28SparseMain
import K28SeventeenTransport

set_option maxRecDepth 1000000
set_option maxHeartbeats 400000

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.PackedCSR

namespace Elkies28.K28SpecialRow17

noncomputable section

open Elkies28.K28OrdinaryPresentation
open Elkies28.K28SparseRowAssembly
open Elkies28.SeventeenFibre

/-- The exceptional scalar row above 17, with exponents two and one, is the
literal retained image of the accepted exact decomposition `(17)=w²u`. -/
theorem ordinaryPi_A_row_133643 :
    ordinaryPi (FullData.A.row (133643 : Fin 149155)) = 0 := by
  have hdecode : decode 131072 32 (FullData.rowCode 133643) =
      [(11, 4), (12, 2)] := by decide +kernel
  have hu : UniqueCols [(11, 4), (12, 2)] := by decide
  have hb : ∀ e ∈ [(11, 4), (12, 2)], e.1 < 92945 := by decide
  have ht0 : rawEntryTerm (11, 4) =
      (2 : ℤ) • Additive.ofMul w.classGroupMk := by rfl
  have ht1 : rawEntryTerm (12, 2) =
      (1 : ℤ) • Additive.ofMul u.classGroupMk := by rfl
  have hzero : (2 : ℤ) • Additive.ofMul w.classGroupMk +
      (1 : ℤ) • Additive.ofMul u.classGroupMk = 0 := by
    calc
      _ = Additive.ofMul (w.classGroupMk ^ 2 * u.classGroupMk) := by
        simp [two_zsmul, pow_two]
      _ = Additive.ofMul 1 :=
        congrArg Additive.ofMul classGroupMk_ramified_sq_mul_simple_eq_one
      _ = 0 := rfl
  have hrel : ([(11, 4), (12, 2)].map rawEntryTerm).sum = 0 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1]
    simpa using hzero
  exact ordinaryPi_A_of_decoded_entry_sum (133643 : Fin 149155) _ hdecode hu hb hrel

#print sig Elkies28.K28SpecialRow17.ordinaryPi_A_row_133643
#print axioms Elkies28.K28SpecialRow17.ordinaryPi_A_row_133643

end
end Elkies28.K28SpecialRow17
