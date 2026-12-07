import K28KummerWitnessData

namespace Elkies28.PositivityScout

variable {A : Type*} [CommRing A]

theorem list_prod_mem_pow_sum (I : Ideal A) (l : List (A × ℕ))
    (hf : ∀ x ∈ l, x.1 ∈ I ^ x.2) :
    (l.map Prod.fst).prod ∈ I ^ (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      exact Ideal.mul_mem_mul (hf a (by simp)) (ih (fun x hx => hf x (by simp [hx])))

/-- Exact linearized product congruence with graded ideal powers. -/
theorem list_prod_sub_prod_mem_pow_add_one
    (I : Ideal A) (l : List (A × A × ℕ))
    (hf : ∀ x ∈ l, x.1 ∈ I ^ x.2.2)
    (hg : ∀ x ∈ l, x.2.1 ∈ I ^ x.2.2)
    (hd : ∀ x ∈ l, x.1 - x.2.1 ∈ I ^ (x.2.2 + 1)) :
    (l.map Prod.fst).prod - (l.map (fun x => x.2.1)).prod ∈
      I ^ ((l.map (fun x => x.2.2)).sum + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have hghead : a.2.1 ∈ I ^ a.2.2 := hg a (by simp)
      have hfhead : a.1 ∈ I ^ a.2.2 := hf a (by simp)
      have hf'l : ∀ x ∈ l, x.1 ∈ I ^ x.2.2 := fun x hx => hf x (by simp [hx])
      have hg' : ∀ x ∈ l, x.2.1 ∈ I ^ x.2.2 := fun x hx => hg x (by simp [hx])
      have hdtail : ∀ x ∈ l, x.1 - x.2.1 ∈ I ^ (x.2.2 + 1) :=
        fun x hx => hd x (by simp [hx])
      have hp : (a.1 - a.2.1) * (l.map Prod.fst).prod ∈
          I ^ (a.2.2 + 1) * I ^ (l.map (fun x => x.2.2)).sum := by
        apply Ideal.mul_mem_mul (hd a (by simp))
        have hpp := list_prod_mem_pow_sum I (l.map (fun x => (x.1, x.2.2))) (by
          intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          exact hf'l z hz)
        simpa only [List.map_map, Function.comp_def] using hpp
      have hq : a.2.1 * ((l.map Prod.fst).prod - (l.map (fun x => x.2.1)).prod) ∈
          I ^ a.2.2 * I ^ ((l.map (fun x => x.2.2)).sum + 1) :=
        Ideal.mul_mem_mul hghead (ih hf'l hg' hdtail)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [show (a.1 * (l.map Prod.fst).prod - a.2.1 * (l.map (fun x => x.2.1)).prod) =
          (a.1 - a.2.1) * (l.map Prod.fst).prod +
            a.2.1 * ((l.map Prod.fst).prod - (l.map (fun x => x.2.1)).prod) by ring]
      rw [show a.2.2 + (l.map (fun x => x.2.2)).sum + 1 =
          a.2.2 + 1 + (l.map (fun x => x.2.2)).sum by omega, pow_add]
      apply Ideal.add_mem
      · exact hp
      · convert hq using 1 <;> rw [← pow_add, ← pow_add] <;> congr 1 <;> omega

end Elkies28.PositivityScout
