module

public import Erdos711.Tail

@[expose] public section

/-! # All initial blocks, including those shorter than the moment threshold -/

open Filter Finset Real
namespace Erdos711

private lemma prime_count_le {q : ℕ} (n L : ℕ) (hq : 0 < q) :
    (#(largePrimes n L q) : ℝ) * log 2 ≤ log q := by
  let s := largePrimes n L q
  have h (p : ℕ) (hp : p ∈ s) : p.Prime ∧ p ∣ q :=
    ⟨(mem_largePrimes.mp hp).2.1, (mem_largePrimes.mp hp).2.2.2⟩
  have hprod : 2^#s ≤ q :=
    (pow_card_le_prod s id 2 fun p hp => (h p hp).1.two_le).trans
      (Nat.le_of_dvd hq (prime_product_dvd h))
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hprod)

private lemma short_range {n m L t : ℕ} {A B D y : ℝ} (hadm : Admissible n L t A B D)
    (hL : L ≤ n) (hn : 2 ≤ n) (hlog : log n ≤ y) (hm : (m : ℝ) ≤ exp y)
    (hb : 8 / log 2 * y ≤ B) :
    HasDivisibleDistinctTuple n m (n*L+1) := by
  by_contra hf
  obtain ⟨d, _, hhit⟩ := row_certificate hadm hf
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hny := (log_le_iff_le_exp hn0).mp hlog
  have h2y := hn'.trans hny
  have hj (j : ℕ) (h : j ∈ Icc 1 L) :
      (#(largePrimes n L (m/d+j)) : ℝ) ≤ B/4 := by
    obtain ⟨hj1, hjL⟩ := mem_Icc.mp h
    have hp : 0 < m/d+j := Nat.add_pos_right _ hj1
    have hq : ((m/d+j : ℕ) : ℝ) ≤ exp (y+y) := by
      rw [exp_add]
      have hd : ((m/d : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.div_le_self m d
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast hjL.trans hL
      rw [Nat.cast_add]
      nlinarith
    have h₁ := (prime_count_le n L hp).trans ((log_le_iff_le_exp (by positivity)).mpr hq)
    rw [div_mul_eq_mul_div, div_le_iff₀ h₂] at hb
    exact le_of_mul_le_mul_right (by linarith) h₂
  apply hhit.not_ge
  calc
    _ ≤ ∑ j ∈ Icc 1 L, (#(largePrimes n L (m/d+j)) : ℝ) := by
      unfold hits
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ ∈ Icc 1 L, B/4 := sum_le_sum hj
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_div_assoc]

/-- The same type of exceptional fraction holds for all initial blocks, at
a smaller exponent. The short blocks have no exceptions at all. -/
theorem initial_tail {t : ℕ} {u c : ℝ}
    (ht : 0 < t) (hu : 1/((t : ℝ)+2) < u) (hu' : u ≤ 1)
    (hc : 0 < c) (hcu : c < u/t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
      (#(failures n ⌈(n : ℝ)^u⌉₊ 0 T) : ℝ) ≤ T * exp (-C * (n : ℝ)^c) := by
  have htu : 1 < u*((t : ℝ)+2) := (div_lt_iff₀ (by positivity)).mp hu
  have hu₀ : 0 < u := lt_trans (by positivity) hu
  obtain ⟨b, hcb, hbu⟩ := exists_between hcu
  have hb := hc.trans hcb
  have hbt := (lt_div_iff₀ (by positivity)).mp hbu
  refine ⟨b/16, by positivity, ?_⟩
  filter_upwards [admissible_eventually hb hbt htu hu',
    translated_tail_of_budget htu hu' hb hbt hc (by linarith : c < u+b),
    eventually_absorb hcb (8 / log 2), log_bound hc (by norm_num : (0:ℝ) < 1),
    eventually_ge_atTop 2] with n ha hlong hpow hlog hn
  intro T
  rcases le_total (exp ((n : ℝ)^c)) (T : ℝ) with h | h
  · exact hlong 0 T h
  obtain ⟨A, D, hadm⟩ := ha
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL : ⌈(n : ℝ)^u⌉₊ ≤ n := Nat.ceil_le.mpr
    ((rpow_le_rpow_of_exponent_le hn' hu').trans_eq (rpow_one _))
  rw [one_mul] at hlog
  classical
  have hempty : failures n ⌈(n : ℝ)^u⌉₊ 0 T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro m hm
    obtain ⟨hmI, hf⟩ := mem_filter.mp hm
    have hmt : m ≤ T := by have := mem_Ico.mp hmI; omega
    exact hf (short_range hadm hL hn hlog ((Nat.cast_le.mpr hmt).trans h) hpow)
  rw [hempty, card_empty, Nat.cast_zero]
  positivity

end Erdos711
