import FullData.ExactChecks

/-! Optional exact signed-projection theorem, kept out of the direct rank closure. -/

namespace FullData

open Elkies28.PackedCSR

/-- Exact range criterion for the actual signed payload and projection. -/
theorem keep_exact (c : Fin 92945) :
    c ∈ Set.range keep ↔ ∃ i : Fin 149155,
      (raw 131072 32 rowCode).map (Int.castRingHom (ZMod 2)) i c ≠ 0 :=
  full_check_sound ExactChecks.exact_full_check c

#print axioms keep_exact

end FullData
