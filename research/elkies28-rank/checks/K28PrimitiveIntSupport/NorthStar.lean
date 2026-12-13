import K28PrimitiveIntSupport
namespace Elkies28.K28PrimitiveIntSupport

-- Desired final interface, with ALL column relations and support-completeness
-- facts left as hypotheses. This asserts no reconstructed primitive data.
#check fun (q : Nat → Int) (det : Int) (ts : Nat → List Term)
  (h : ∀ j : Fin 92638, blockOK q j.val (ts j.val) det = true)
  (hcomplete : ∀ j : Fin 92638,
    (((ts j.val).map sparseTerm).map Prod.fst).toFinset =
      columnSupport 92638 q (actualA · j.val)) =>
  fun j : Fin 92638 => full_selected_column_relation (h j) (hcomplete j)
end Elkies28.K28PrimitiveIntSupport
