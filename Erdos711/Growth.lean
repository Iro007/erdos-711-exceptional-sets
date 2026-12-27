module

public import Erdos711.Divisors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Uniform subpower growth of the divisor count -/

open Filter Finset
namespace Erdos711

private lemma euler_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, 0 < d → (#d.divisors : ℝ) ≤ C * (d : ℝ)^a := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2)
  let c := (2 : ℝ)^a - 1
  have hc : 0 < c := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha)
  let K := 1 + c⁻¹
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have local_bound (p e : ℕ) (hp : p.Prime) :
      ((e : ℝ)+1) ≤ (if p < N then K else 1) * ((p : ℝ)^e)^a := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (e : ℝ),
      Real.rpow_mul_natCast (by positivity)]
    by_cases h : p < N
    · rw [ite_eq_left h]
      have he := one_add_mul_le_pow (show -2 ≤ c by linarith) e
      have hpow : (1 + c)^e ≤ ((p : ℝ)^a)^e := by
        rw [show 1 + c = (2 : ℝ)^a by unfold c; ring]
        exact pow_le_pow_left₀ (by positivity)
          (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) ha.le) _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (he.trans hpow) (by linarith : 0 ≤ K))
      unfold K
      field_simp
      nlinarith [show 0 ≤ (e : ℝ) * c^2 by positivity]
    · rw [ite_eq_right h, one_mul]
      have h2 : (2 : ℝ) ≤ (p : ℝ)^a := hN p (le_of_not_gt h)
      exact le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := e)))
        (pow_le_pow_left₀ (by norm_num) h2 e)
  refine ⟨K^N, one_le_pow₀ hK, ?_⟩
  intro d hd
  have hpow : ∏ p ∈ d.primeFactors, ((p : ℝ) ^ d.factorization p) ^ a = (d : ℝ)^a := by
    rw [Real.finsetProd_rpow _ _ (by intros; positivity)]
    congr 1
    have h : (d : ℝ) = ↑(∏ p ∈ d.primeFactors, p ^ d.factorization p) := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hd.ne'
    simpa only [Nat.cast_prod, Nat.cast_pow] using h.symm
  have hsmall : ∏ p ∈ d.primeFactors, (if p < N then K else 1) ≤ K^N := by
    rw [← prod_filter, prod_const]
    apply pow_le_pow_right₀ hK
    exact (card_le_card (t := range N) (fun p hp =>
      mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range N)
  rw [Nat.card_divisors hd.ne', Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ d.primeFactors, (if p < N then K else 1) *
           ((p : ℝ) ^ d.factorization p) ^ a := by
      exact prod_le_prod₀ (by intros; positivity)
        (fun p hp => local_bound p _ (Nat.prime_of_mem_primeFactors hp))
    _ ≤ _ := by
      rw [prod_mul_distrib, hpow]
      exact mul_le_mul_of_nonneg_right hsmall (by positivity)

lemma eventually_absorb {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^a ≤ (n : ℝ)^b := by
  filter_upwards [eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop C] with n hn h
  have hn' : 0 < (n : ℝ) := by positivity
  change C ≤ (n : ℝ)^(b-a) at h
  rwa [Real.rpow_sub hn', le_div_iff₀ (Real.rpow_pos_of_pos hn' _)] at h

lemma uniform_divisor_bound {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ n → (#d.divisors : ℝ) ≤ (n : ℝ)^a := by
  obtain ⟨C, hC, hc⟩ := euler_bound (half_pos ha)
  filter_upwards [eventually_absorb (half_lt_self ha) C] with n hn
  intro d hd hdn
  exact (hc d hd).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdn) (half_pos ha).le)
    (by linarith : 0 ≤ C)).trans hn)

end Erdos711
