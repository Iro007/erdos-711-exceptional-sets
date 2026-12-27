module

import Erdos711

/-! Direct check of the numerical example in the paper. The conclusion
spells out the interval, divisibility and injection without using the
project's definitions of a failure or matching. -/

open Erdos711 Finset Filter Real

open scoped Classical in
theorem exact_example :
    ∀ᶠ n : ℕ in atTop, ∀ M T : ℕ, exp ((n : ℝ)^(2/5 : ℝ)) ≤ T →
      (#((Ico M (M+T)).filter (fun m => ¬ ∃ a : Fin n → ℕ, Function.Injective a ∧
          ∀ i : Fin n, m < a i ∧ a i < m + (n * ⌈(n : ℝ)^(7/25 : ℝ)⌉₊ + 1) ∧
            (i.val+1) ∣ a i)) : ℝ) ≤ T * exp (-(13/1600) * (n : ℝ)^(2/5 : ℝ)) := by
  have h := translated_tail_of_budget (t := 2) (u := 7/25) (b := 13/100) (c := 2/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (13/100 : ℝ)/16 = 13/1600 by norm_num] at h
  exact h

#print axioms exact_example
